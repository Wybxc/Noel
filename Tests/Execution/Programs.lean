import Tests.Execution

/-! Run the linked programs and deliberately broken variants. A change in
the examples changes the computations exercised by these tests. -/
namespace Noel.Tests.Programs
open Noel Noel.HeapLang Noel.Tests.Execution

private def check (p : Bool) (msg : String) : IO Unit :=
  unless p do throw (IO.userError msg)

private def code : Code := CAS.code (Linked.code id)

/-- Run with fresh addresses 0, 1, …, preserving all scheduler choices. -/
private def runsOf (e : Expr) (fuel : Nat := 28) (ρ := code) : List Run :=
  explore ρ fuel [e] .empty []

private def treeValue : Traversal.Tree → Val
  | .node xs => .node (xs.map treeValue)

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
      let x := treeValue t
      let [r] := runsOf (.call (.closure 0 .unit) x)
        | throw (IO.userError "unexpected heap copy schedule")
      let entered := r.trace.countP fun a => match a.event with
        | .call 0 .unit _ => true
        | _ => false
      check (r.stop == .finished [x] && entered == visits) "HeapLang copy changed a node or visit count"
      tested := tested + 1
  let t := Traversal.Tree.node [.node []]
  let some (out,_) := Map.run (fun _ _ => .ret (.node [])) 10 (.copy t) 0
    | throw (IO.userError "bad map control did not run")
  check (Map.shape out != Map.shape t) "failed to detect map dropping a child"
  IO.println s!"map   {tested} ordered trees copied in both languages, one callback per node"

private def checkLandin : IO Unit := do
  let a := Val.loc 0
  let f := Val.closure 1 a
  for n in [:32] do
    let [result] := runsOf (Landin.knot 1 n) 110
      | throw (IO.userError "unexpected knot branching")
    check (result.stop == .finished [0] && result.store.heap.lookup 0 == some f) "bad knot return"
    let loads := result.trace.countP (·.event == .load 0 f)
    let calls := result.trace.filterMap fun act =>
      match act.event with
      | .call 1 (.loc 0) (.nat x) => some x
      | _ => none
    check (loads == n+1 && calls == (List.range (n+1)).reverse) "knot did not follow its pointer"
  let [loop] := runsOf (Landin.knot 1 1) 34 (Linked.code Nat.succ)
    | throw (IO.userError "unexpected loop branching")
  check (loop.stop == .cutoff && loop.trace.countP (·.event == .call 1 a 1) == 10)
    "nondecreasing knot should repeat its positive input"
  let bad : Code := fun f c x => if x = 0 then some (.ret 1) else code f c x
  let [wrong] := runsOf (Landin.knot 1 2) 16 bad
    | throw (IO.userError "unexpected wrong-base branching")
  check (wrong.stop == .finished [1]) "wrong base was not observable"
  let [missing] := runsOf (Landin.knot 1 1) 10 (fun _ _ _ => none)
    | throw (IO.userError "unexpected unresolved-call branching")
  check (missing.stop == .blocked) "unlinked pointer should be stuck"
  IO.println "knot  32 countdowns, a live cycle, a bad base and a missing closure"

private def missed (a : Action) : Bool :=
  match a.event with
  | .cas _ seen old _ => seen != old
  | _ => false

private def checkCounter : IO Unit := do
  let program := Counter.program (Modify.call 5)
  let runs := runsOf program
  let mut retried := 0
  for r in runs do
    check (r.store.heap.lookup 0 == some 2 && (r.stop == .finished [1,2] || r.stop == .finished [2,1]))
      s!"bad concurrent result {repr r.stop}"
    let failures := r.trace.countP missed
    let reads := r.trace.countP fun a => match a.event with
      | .load 0 _ => true
      | _ => false
    check (failures ≤ 1 && reads == 2 + failures) "each failed compare must cause a fresh read"
    if failures == 1 then retried := retried + 1
  check (runs.any (·.stop == .finished [1,2]) && runs.any (·.stop == .finished [2,1]))
    "both possible orders must occur"
  check (0 < retried && retried < runs.length) "expected both stale and uncontended observations"
  let noRetry : Code := fun _ a _ => some (.seq (.load a) fun n =>
    .seq (.cas a n (CAS.bump n).1) fun _ => .ret (CAS.bump n).2)
  let lost := runsOf program 20 noRetry
  check (lost.any fun r => r.store.heap.lookup 0 == some 1 && r.stop == .finished [1,1])
    "failed to detect a lost update without retry"
  let [stuck] := runsOf (.fork (.call (.closure 99 .unit) 0))
    | throw (IO.userError "unexpected missing-child branching")
  check (stuck.stop == .blocked) "a returned parent cannot excuse a stuck child"
  IO.println s!"CAS   {runs.length} complete schedules, {retried} retries, both return orders, final value 2"

private def checkStack : IO Unit := do
  let mut count := 0
  for x in [Val.unit, .node [], .closure 2 (.loc 42)] do
    let runs := runsOf (Stack.race (fun a v => Modify.call 6 (.node [a,v])) (Modify.call 7) x)
    let empty := runs.countP (·.stop == .finished [.unit,.unit])
    check (0 < empty && empty < runs.length && runs.any (fun r => r.trace.any missed))
      "expected both stack orders and a retry"
    for r in runs do
      let h := r.store.heap.lookup 0
      check ((r.stop == .finished [.unit,.unit] && h == some (.node [x])) ||
        (r.stop == .finished [.node [x],.unit] && h == some (.node [])))
        "stack pop lost or duplicated the pushed value"
    count := count + runs.length
  IO.println s!"stack {count} complete schedules across unit, tree and closure payloads"

private def respectsLock (r : Run) : Bool := Id.run do
  let mut owner : Option Nat := none
  for a in r.trace do
    match a.event with
    | .cas 0 old (.nat 0) (.nat 1) =>
      if old == 0 then
        if owner.isSome then return false
        owner := some a.tid
      else
        if old != 1 || owner.isNone || owner == some a.tid then return false
    | .store 0 (.nat 1) (.nat 0) =>
      if owner != some a.tid then return false
      owner := none
    | .call 0 _ _ | .load 1 _ | .store 1 _ _ =>
      if owner != some a.tid then return false
    | .alloc .. | .silent | .fork | .call 2 _ _ => pure ()
    | _ => return false
  let word := r.store.heap.lookup 0
  match r.stop with
  | .blocked => return false
  | .cutoff => return owner.isSome == (word == some 1)
  | .finished vs =>
    return vs == [.unit,.unit] && owner.isNone && word == some 0 &&
      r.trace.countP (·.event == .store 0 1 0) == 2

/-- Alternate enabled workers on larger inputs without treating this as a
fairness assumption of the semantics or the safety theorem. -/
private def alternate : Nat → List Expr → Store → Nat → List Action → Run
  | fuel, ts, s, last, acc =>
    match choices code s [] ts with
    | none => ⟨.blocked,s,acc.reverse⟩
    | some [] => ⟨.finished (ts.filterMap asVal),s,acc.reverse⟩
    | some (first :: rest) =>
      match fuel with
      | 0 => ⟨.cutoff,s,acc.reverse⟩
      | n+1 =>
        let d := ((first :: rest).find? (·.action.tid != last)).getD first
        alternate n d.pool d.store d.action.tid (d.action :: acc)

private def checkLock : IO Unit := do
  let call := Lock.withLock 2 (.loc 0) (.ret 4)
  let program := Expr.seq (.alloc 0) fun a => Lock.race 2 a (.ret 4)
  let runs := runsOf program 19
  check (runs.all respectsLock) "overlapping critical sections, invalid release or stuck worker"
  let completed := runs.countP (·.stop == .finished [.unit,.unit])
  let retries := runs.countP fun r => r.stop == .finished [.unit,.unit] && r.trace.any missed
  check (0 < retries && retries < completed && completed < runs.length)
    "expected uncontended paths, crossed attempts and live prefixes"
  let forged := Expr.seq (.alloc 0) fun a => .seq (.fork call) fun _ => .store a 0
  let invalid := runsOf forged 14
  check (invalid.any fun r => !respectsLock r) "failed to detect a forged release"
  let t := Val.node [1, .node [2,3], .node []]
  let nested := alternate 160 [Lock.program 2 0 t] .empty 0 []
  check (nested.stop == .finished [.unit,.unit] && nested.store.heap.lookup 1 == some t &&
    respectsLock nested && nested.trace.any missed) "callback outside of the critical section"
  let callbacks := nested.trace.countP fun a => match a.event with
    | .call 0 _ _ => true
    | _ => false
  check (callbacks == 12) "each worker should make six recursive entries"
  IO.println s!"lock  {callbacks} callback entries under contention in one alternating run"
  IO.println s!"lock  {completed} completions and {runs.length-completed} live prefixes at depth 19, {retries} completed after contention"

/-- Only the winner may read the separate payload. It re-enters the
already empty slot inside the base case of the recursive job. -/
private def validRace (n : Nat) (r : Run) : Bool := Id.run do
  let .finished [parent,child] := r.stop | return false
  let winner := if parent == .unit then 1 else 0
  let out := Val.node [.nat n]
  if r.store.heap.lookup 0 != some .unit || r.store.heap.lookup 1 != some 42 ||
      !((parent == out && child == .unit) || (child == out && parent == .unit)) then return false
  let f := Once.target 3 (.loc 0) (.loc 1)
  let claims := r.trace.filter fun a => match a.event with
    | .cas 0 _ old .unit => old == f
    | _ => false
  let [first,second,third] := claims | return false
  if first.tid != winner || first.event != .cas 0 f f .unit ||
      second.event != .cas 0 .unit f .unit || third.event != second.event ||
      second.tid == third.tid then return false
  let reads := r.trace.filter (·.event == .load 1 42)
  if reads.map (·.tid) != [winner] then return false
  let calls := r.trace.filterMap fun a => match a.event with
    | .call 3 _ (.nat x) => some (a.tid,x)
    | _ => none
  if calls != (List.range (n+1)).reverse.map (winner,·) then return false
  let workers := r.trace.filter fun a => match a.event with
    | .call 4 _ _ => true
    | _ => false
  return workers.length == 3 && workers.countP (·.tid == winner) == 2

private def checkOnce : IO Unit := do
  let mut count := 0
  let mut parents := 0
  for n in [0,1,2,4] do
    let runs := runsOf (Once.program 3 (.nat n) 42) (32 + 2*n)
    check (runs.all (validRace n)) "bad slot result, blocked thread, duplicate claim or unfinished trace"
    let wins := runs.countP (·.stop == .finished [.node [.nat n],.unit])
    check (0 < wins && wins < runs.length) "both winners must be possible"
    count := count + runs.length
    parents := parents + wins
  let a := Val.loc 0
  let d := Val.loc 1
  let f := Once.target 3 a d
  let missing : Code := fun tag env x => if tag == 3 then none else code tag env x
  let trial := fun v => Expr.seq (.alloc v) fun l => Once.race 3 l d 1
  let empty := runsOf (trial .unit) 16 missing
  check (!empty.isEmpty && empty.all (·.stop == .finished [.unit,.unit]))
    "an empty slot tried to call the job"
  let unlinked := runsOf (trial f) 16 missing
  check (!unlinked.isEmpty && unlinked.all (·.stop == .blocked))
    "successful removal of an unlinked job must get stuck"
  let broken : Code := fun tag _ x => some (if tag == 3 then .ret x else
    .seq (.load a) fun seen => if seen == f then
      .seq (.call f x) fun v => .ret (.node [v]) else .ret .unit)
  let duplicate := runsOf (trial f) 18 broken
  check (duplicate.any fun r => r.stop == .finished [.node [1], .node [1]])
    "read-only removal did not expose the duplicate job"
  IO.println s!"once  {count} complete schedules, {parents} parent wins, {count-parents} child wins, one job per race"

private def checkHeap : IO Unit := do
  let [r] := runsOf (Cells.two 1 2) | throw (IO.userError "unexpected allocation branching")
  check (r.stop == .finished [2] && r.store.heap.lookup 0 == none && r.store.heap.lookup 1 == none)
    "independent cells were confused or not freed"
  let dangling := Expr.seq (.alloc 1) fun a => .seq (.free a) fun _ => .load a
  let [bad] := runsOf dangling | throw (IO.userError "unexpected free schedule")
  check (bad.stop == .blocked) "read after free succeeded"
  let t := Val.node [.node [],.nat 1]
  let together := alternate 240 [Linked.combined t 3 .unit] .empty 0 []
  let .finished [main, .unit, other] := together.stop
    | throw (IO.userError "linked run did not return all three values")
  check (((main == .unit && other == .node [.unit]) || (main == .node [.unit] && other == .unit)) &&
    together.store.next == 5 && together.store.heap.lookup 1 == some t)
    "a linked child used the wrong payload or slot"
  IO.println "heap  two cells freed, dangling load blocked, linked run on five fresh addresses"

#eval show IO Unit from do
  checkMap
  checkLandin
  checkLock
  checkCounter
  checkOnce
  checkStack
  checkHeap

end Noel.Tests.Programs
