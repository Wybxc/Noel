import Std

/-! Compare direct WP, registered rows and open calls on a finite source
language. A query gives an entry, a cell holding a function identifier and a
two-bit set of acceptable Boolean returns. See the design document for the
interpretation and scope of the experiment. -/
namespace Noel.Tests.Decision

private inductive Body where
  | zero | one | fault | call0 | call1 | callCell | write0 | write1
  | either | flipCall | orFault | cellValue
  deriving Repr

private def bodies : List Body := [
  .zero, .one, .fault, .call0, .call1, .callCell, .write0, .write1,
  .either, .flipCall, .orFault, .cellValue]

private abbrev Program := Body × Body
private abbrev Query := Nat × Nat × Nat
private abbrev Table := List Query

private def queries : Table :=
  [0, 1].flatMap fun f =>
    [0, 1].flatMap fun c =>
      (List.range 4).map fun q => (f, c, q)

private def visible := queries.filter (·.1 == 0)

private def subset (xs ys : Table) := xs.all ys.contains

private def accepts (op : Body) (t : Table) (c q : Nat) : Bool :=
  match op with
  | .zero => q.testBit 0
  | .one => q.testBit 1
  | .fault | .orFault => false
  | .cellValue => q.testBit c
  | .either => t.contains (0, c, q) && t.contains (1, c, q)
  | .flipCall => t.contains (c, c, (q % 2) * 2 + q / 2)
  | .callCell => t.contains (c, c, q)
  | .call0 => t.contains (0, c, q)
  | .call1 => t.contains (1, c, q)
  | .write0 => t.contains (0, 0, q)
  | .write1 => t.contains (1, 1, q)

private def step (p : Program) (t : Table) : Table :=
  queries.filter fun (f, c, q) => accepts (if f == 0 then p.1 else p.2) t c q

/-- A monotone ascending or descending chain can change at most 16 times. -/
private def fixed (next : Table → Table) (start : Table) : Table := Id.run do
  let mut t := start
  for _ in [:queries.length + 1] do
    let u := next t
    if u == t then return t
    t := u
  panic! "finite table did not stabilize"

/-- An independent search for a bad finite execution. The pending return
continuations compose to identity or negation, so there are eight states.
Each previously unseen state enqueues at most two successors. -/
private def safe (p : Program) (entry cell post : Nat) : Bool := Id.run do
  let mut todo := [(entry, cell, 0)]
  let mut seen := []
  for _ in [:17] do
    let s :: rest := todo | return true
    todo := rest
    if seen.contains s then continue
    seen := s :: seen
    let (f, c, neg) := s
    match (if f == 0 then p.1 else p.2) with
    | .fault | .orFault => return false
    | .zero => unless post.testBit neg do return false
    | .one => unless post.testBit (1 - neg) do return false
    | .cellValue => unless post.testBit (c ^^^ neg) do return false
    | .either => todo := (0, c, neg) :: (1, c, neg) :: todo
    | .flipCall => todo := (c, c, 1 - neg) :: todo
    | .callCell => todo := (c, c, neg) :: todo
    | .call0 => todo := (0, c, neg) :: todo
    | .call1 => todo := (1, c, neg) :: todo
    | .write0 => todo := (0, 0, neg) :: todo
    | .write1 => todo := (1, 1, neg) :: todo
  return todo.isEmpty

/-- A stronger registered postcondition also discharges a weaker query. -/
private def lookup (t : Table) : Table :=
  queries.filter fun (f, c, q) =>
    t.any fun (g, d, r) => f == g && c == d && (r &&& q) == r

private def smallTables : List Table :=
  queries.zipIdx.flatMap fun (x, i) =>
    [x] :: (queries.drop (i + 1)).map (fun y => [x, y])

#guard bodies.length == 12 && queries.length == 16 && smallTables.length == 136
#guard (fixed (step (.call0, .one)) queries).contains (0, 0, 0)
#guard !(fixed (step (.call0, .one)) []).contains (0, 0, 0)
#guard !(fixed (step (.one, .zero)) queries).contains (0, 0, 1)
#guard (fixed (step (.write0, .one)) queries).contains (0, 1, 1)
#guard let forged := [(0, 0, 1)]
       (lookup forged).contains (0, 0, 1) && !subset forged (step (.one, .one) forged)

private def checkClosed : IO Unit := do
  let mut (accepted, total, valid, registered, missing, indirect) := (0, 0, 0, 0, 0, 0)
  for a in bodies do
    for b in bodies do
      let p := (a, b)
      let nu := fixed (step p) queries
      let mu := fixed (step p) []
      let oracle := queries.filter fun (f, c, q) => safe p f c q
      unless subset mu nu && nu == step p nu && nu == oracle && nu == lookup nu do
        throw (IO.userError s!"fixed points, lookup or forward search disagree at {repr p}")
      accepted := accepted + nu.length
      total := total + mu.length
      -- Withhold entry 1, then prune rows that depend on missing evidence.
      let kept := fixed (fun t => t.filter (step p t).contains) (nu.filter visible.contains)
      let certified := lookup kept
      unless subset kept (step p kept) && subset certified nu do
        throw (IO.userError s!"invalid restricted table at {repr p}")
      let lost := nu.filter fun k => !certified.contains k
      registered := registered + certified.length
      missing := missing + lost.length
      indirect := indirect + (lost.filter visible.contains).length
      for cert in smallTables do
        if subset cert (step p cert) then
          valid := valid + 1
          unless subset cert nu do throw (IO.userError s!"invalid certificate at {repr p}")
  let counts := (accepted, total, valid, registered, missing, indirect)
  unless counts == (1408, 360, 3512, 432, 976, 272) do
    throw (IO.userError s!"unexpected closed query counts {counts}")

/-- A client sees only the callback contract. Compare its justified queries
with the intersection over all compatible hidden implementations. -/
private def checkOpen : IO Unit := do
  let expected := [(68, 59), (52, 78), (52, 77), (44, 110)]
  for promised in [:4] do
    let contract := [(1, 0, promised), (1, 1, promised)]
    let boundary := lookup contract
    let mut hits := 0
    let mut worlds := 0
    for client in bodies do
      let models := bodies.map fun b => fixed (step (client, b)) queries
      let compatible := models.filter (subset contract)
      if compatible.isEmpty then throw (IO.userError "vacuous callback contract")
      let robust := visible.filter fun k => compatible.all (·.contains k)
      let justified := fixed (fun t => visible.filter fun (_, c, q) =>
        accepts client (t ++ boundary) c q) visible
      unless justified == robust do
        throw (IO.userError s!"callback mismatch at {repr client}, postcondition {promised}")
      hits := hits + justified.length
      worlds := worlds + compatible.length
    unless expected[promised]? == some (hits, worlds) do
      throw (IO.userError s!"unexpected open query counts {promised}, {hits}, {worlds}")

#eval checkClosed
#eval checkOpen

end Noel.Tests.Decision
