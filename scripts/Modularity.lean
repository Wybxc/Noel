import Tests.Execution

/-! Run the linked programs and deliberately broken variants. A change in
the examples changes the computations exercised by this script. -/
open Noel Noel.Cell Noel.Shared Noel.Tests.Execution

private def check (p : Bool) (msg : String) : IO Unit :=
  unless p do throw (IO.userError msg)

private def checkMap : IO Unit := do
  let rows := Map.trees 5
  check (rows.map (·.size) == #[1,1,2,5,14,42]) "unexpected tree counts"
  let mut tested := 0
  for row in rows, n in [:rows.size] do
    check ((row.toList.map Map.shape).eraseDups.length == row.size) "duplicate shape"
    for t in row do
      let some (out,visits) := Map.run Traversal.traverse 100 (.copy t) 0
        | throw (IO.userError "map did not return")
      check (Map.shape out == Map.shape t && visits == n+1) "map omitted a visit or changed the tree"
      tested := tested + 1
  let t := Traversal.Tree.node [.node []]
  let some (out,_) := Map.run (fun _ _ => .ret (.node [])) 10 (.copy t) 0
    | throw (IO.userError "bad map control did not run")
  check (Map.shape out != Map.shape t) "failed to detect map dropping a child"
  IO.println s!"map   {tested} ordered trees copied with one callback per node"

private def checkLandin : IO Unit := do
  let f := 17
  for n in [:32] do
    let [result] := explore (Landin.table f id) 110 [Landin.knot f n] 99 []
      | throw (IO.userError "nondeterministic knot")
    check (result.stop == .finished [0] && result.word == f) "bad knot return"
    let loads := result.trace.countP (·.event == .load)
    let calls := result.trace.filterMap fun a =>
      match a.event with
      | .call g x => some (g,x)
      | _ => none
    check (loads == n+1 && calls == ((List.range (n+1)).reverse.map (f,·)))
      "knot did not follow its pointer"
  let [loop] := explore (Landin.table f Nat.succ) 32 [Landin.knot f 1] 99 []
    | throw (IO.userError "unexpected loop branching")
  check (loop.stop == .cutoff && loop.trace.countP (·.event == .call f 1) == 10)
    "nondecreasing knot should repeat its positive input"
  let bad : Code := fun _ x => some (if x = 0 then .ret 1 else Landin.rhs id x)
  let [wrong] := explore bad 16 [Landin.knot f 2] 0 []
    | throw (IO.userError "unexpected wrong-base branching")
  check (wrong.stop == .finished [1]) "wrong base was not observable"
  let [missing] := explore (Landin.table f id) 8 [Landin.dispatch 1] 99 []
    | throw (IO.userError "unexpected unresolved-call branching")
  check (missing.stop == .blocked) "unlinked pointer should be stuck"
  IO.println "knot  32 countdowns returned zero, repeated input stayed live, bad base and missing address detected"

private def missed (a : Action) : Bool :=
  match a.event with
  | .cas old _ => a.before != old
  | _ => false

private def checkCounter : IO Unit := do
  let runs := explore (Counter.table 0) 20 [Counter.race 0] 0 []
  let mut retried := 0
  for r in runs do
    check (r.word == 2 && (r.stop == .finished [1,2] || r.stop == .finished [2,1]))
      s!"bad concurrent result {repr r}"
    let failures := r.trace.countP missed
    check (failures ≤ 1 && r.trace.countP (·.event == .load) == 2 + failures)
      "each failed compare must cause a fresh read"
    if failures == 1 then retried := retried + 1
  check (runs.any (·.stop == .finished [1,2]) && runs.any (·.stop == .finished [2,1]))
    "both possible orders must occur"
  check (0 < retried && retried < runs.length) "expected both stale and uncontended observations"
  let noRetry : Code := fun _ _ => some (.seq .load fun n =>
    .seq (.cas n (n+1)) fun _ => .ret (n+1))
  let lost := explore noRetry 20 [Counter.race 0] 0 []
  check (lost.any (fun r => r.word == 1 && r.stop == .finished [1,1]))
    "failed to detect a lost update without retry"
  let [stuck] := explore (Counter.table 0) 2 [.fork (.call 1 0)] 0 []
    | throw (IO.userError "unexpected missing-child branching")
  check (stuck.stop == .blocked) "a returned parent cannot excuse a stuck child"
  IO.println s!"CAS   {runs.length} complete schedules, {retried} retries, both return orders, final word 2"

private def respectsLock (r : Run) : Bool := Id.run do
  let mut owner : Option Nat := none
  for a in r.trace do
    match a.event with
    | .cas 0 1 =>
      if a.before == 0 then
        if owner.isSome || a.after != 1 then return false
        owner := some a.tid
      else
        if owner.isNone || owner == some a.tid || a.after != 1 then return false
    | .store 0 =>
      if owner != some a.tid || a.before != 1 then return false
      owner := none
    | .call 1 _ =>
      if owner != some a.tid then return false
    | .silent | .call _ _ => pure ()
    | _ => return false
  match r.stop with
  | .blocked => return false
  | .cutoff => return (owner.isSome == (r.word == 1))
  | .finished vs =>
    return vs == [0,0] && owner.isNone && r.word == 0 &&
      r.trace.countP (·.event == .store 0) == 2

/-- For the longer recursive callback, alternate enabled workers in one
concrete run. The small nonrecursive callback still uses the full explorer. -/
private def alternate : Nat → List Expr → Nat → Nat → List Action → Run
  | fuel, ts, s, last, acc =>
    match choices LinkedLock.table s [] ts with
    | none => ⟨.blocked,s,acc.reverse⟩
    | some [] => ⟨.finished (ts.filterMap asVal),s,acc.reverse⟩
    | some (first :: rest) =>
      match fuel with
      | 0 => ⟨.cutoff,s,acc.reverse⟩
      | n+1 =>
        let d := ((first :: rest).find? (·.action.tid != last)).getD first
        alternate n d.pool d.word d.action.tid (d.action :: acc)

private def checkLock : IO Unit := do
  let code := LinkedLock.table
  let call := LockClient.withLock 0 (.ret 4)
  let program := LinkedLock.race 0 (.ret 4)
  let runs := explore code 17 [program] 0 []
  check (runs.all respectsLock) "overlapping critical sections, invalid release or stuck worker"
  let completed := runs.countP (·.stop == .finished [0,0])
  let retries := runs.countP fun r => r.stop == .finished [0,0] && r.trace.any missed
  check (0 < retries && retries < completed && completed < runs.length)
    "expected uncontended paths, crossed attempts and live prefixes"
  let forged := Expr.seq (.fork call) fun _ => Expr.store 0
  let invalid := explore code 10 [forged] 0 []
  check (invalid.any fun r => !respectsLock r) "failed to detect a forged release"
  let nested := alternate 120 [LinkedLock.race 0 (.call 1 5)] 0 0 []
  check (nested.stop == .finished [0,0] && respectsLock nested && nested.trace.any missed)
    "the two recursive callbacks must finish inside separate critical sections"
  let callbacks := nested.trace.countP fun a => match a.event with
    | .call 1 _ => true
    | _ => false
  check (callbacks == 12) "each worker should make six recursive entries"
  IO.println s!"lock  {callbacks} callback entries under contention in one alternating run"
  IO.println s!"lock  {completed} completions and {runs.length-completed} live prefixes at depth 17, {retries} completed after contention"

def main : IO Unit := do
  checkMap
  checkLandin
  checkLock
  checkCounter
  IO.println "all four modularity checks passed"
