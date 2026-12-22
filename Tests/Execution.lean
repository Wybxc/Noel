import Examples.Map
import Examples.Shared.LinkedLock
import Examples.Counter
import Examples.Landin
import Examples.Once

/-! Executable transitions for the linked examples. Every transition carries
a proof in the actual example language. These tests do not use WP rules.
The scheduler and observation checks live in scripts/Modularity.lean. -/
namespace Noel.Tests.Execution
open Cell

inductive Event where
  | silent
  | call (f x : Nat)
  | load
  | store (x : Nat)
  | cas (old new : Nat)
  deriving Repr, BEq

structure Move (ρ : Code) (e : Expr) (s : Nat) where
  residual : Expr
  word : Nat
  children : List Expr
  event : Event
  step : Step ρ e s residual word children

/-- Enumerate both alternatives of a choice. In a sequence only the left
operand moves. A continuation runs after the value-resume transition. -/
def moves (ρ : Code) (s : Nat) : (e : Expr) → List (Move ρ e s)
  | .ret _ => []
  | .call f n =>
    match h : ρ f n with
    | none => []
    | some b => [⟨b,s,[],.call f n,.enter h⟩]
  | .load => [⟨.ret s,s,[],.load,.load⟩]
  | .store v => [⟨.ret 0,v,[],.store v,.store⟩]
  | .cas a b => [⟨.ret s,if s = a then b else s,[],.cas a b,.cas⟩]
  | .choose l r => [⟨l,s,[],.silent,.left⟩,⟨r,s,[],.silent,.right⟩]
  | .fork c => [⟨.ret 0,s,[c],.silent,.fork⟩]
  | .seq (.ret v) k => [⟨k v,s,[],.silent,.resume⟩]
  | .seq e k =>
    (moves ρ s e).map fun m =>
      ⟨.seq m.residual k,m.word,m.children,m.event,.move m.step⟩

open Shared.Landin in
/-- For a positive, unchanged input there is a concrete three-step cycle. -/
theorem cycle (f n : Nat) :
    let ρ := table f Nat.succ
    let x := n + 1
    let k : Nat → Expr := fun g => .call g x
    Step ρ (dispatch x) f (.seq (.ret f) k) f [] ∧
    Step ρ (.seq (.ret f) k) f (.call f x) f [] ∧
    Step ρ (.call f x) f (dispatch x) f [] :=
  ⟨.move .load,.resume,.enter (by simp [table,rhs])⟩

structure Action where
  tid : Nat
  before : Nat
  after : Nat
  event : Event
  deriving Repr

structure Choice (ρ : Code) (ts : List Expr) (s : Nat) where
  pool : List Expr
  word : Nat
  action : Action
  step : (lang ρ).PoolStep ts s pool word

/-- Keep the thread order fixed and append the spawn list, just as in
`Language.PoolStep.schedule`. A stuck thread invalidates the entire prefix. -/
def choices (ρ : Code) (s : Nat) (pre : List Expr) :
    (ts : List Expr) → Option (List (Choice ρ (pre ++ ts) s))
  | [] => some []
  | e :: rest => do
    let ms := moves ρ s e
    if (asVal e).isNone && ms.isEmpty then failure
    let here : List (Choice ρ (pre ++ e :: rest) s) := ms.map fun m =>
      ⟨(pre ++ m.residual :: rest) ++ m.children, m.word,
        ⟨pre.length,s,m.word,m.event⟩, .schedule (L := lang ρ) pre rest m.step⟩
    let tail ← choices ρ s (pre ++ [e]) rest
    return here ++ (by simpa only [List.append_assoc,List.singleton_append] using tail)

inductive Stop where
  | finished (vs : List Nat)
  | blocked
  | cutoff
  deriving Repr, BEq

structure Run where
  stop : Stop
  word : Nat
  trace : List Action
  deriving Repr

/-- A cutoff is a live prefix, never a successful execution. Empty queues
of choices are final only after the stuck-thread check in `choices`. -/
def explore (ρ : Code) : Nat → List Expr → Nat → List Action → List Run
  | fuel, ts, s, acc =>
    match choices ρ s [] ts with
    | none => [⟨.blocked,s,acc.reverse⟩]
    | some [] => [⟨.finished (ts.filterMap asVal),s,acc.reverse⟩]
    | some next =>
      match fuel with
      | 0 => [⟨.cutoff,s,acc.reverse⟩]
      | n+1 => next.flatMap fun d => explore ρ n d.pool d.word (d.action :: acc)

/-- The README program with a successor callback. The second invocation
receives the first result. The silent step resumes the continuation. -/
theorem twiceTrace (f x s : Nat) :
    let ρ : Code := fun _ n => some (.ret (n + 1))
    let runs := explore ρ 3 [.seq (.call f x) (.call f)] s []
    runs.map (fun r => (r.trace.map (·.event), r.stop, r.word)) =
      [([.call f x, .silent, .call f (x + 1)], .finished [x + 2], s)] := rfl

namespace Map
open Traversal

structure Advance (m : MapOp) (e : Traversal.Expr) where
  residual : Traversal.Expr
  entries : Nat
  step : Traversal.Step m e () residual () []

def advance (m : MapOp) : (e : Traversal.Expr) → Option (Advance m e)
  | .ret _ => none
  | .copy t => some ⟨m .copy t.children,1,.enter⟩
  | .seq (.ret t) k => some ⟨k t,0,.resume⟩
  | .seq e k =>
    (advance m e).map fun d => ⟨.seq d.residual k,d.entries,.move d.step⟩

def run (m : MapOp) : Nat → Traversal.Expr → Nat → Option (Tree × Nat)
  | 0, _, _ => none
  | fuel+1, e, count =>
    match advance m e with
    | none => (Traversal.asVal e).map (·,count)
    | some d => run m fuel d.residual (count + d.entries)

/-- Plane trees with at most `n` edges, grouped by edge count. A nonempty
forest decomposes uniquely into its first tree and its remaining forest. -/
def trees (n : Nat) : Array (Array Tree) := Id.run do
  let mut rows : Array (Array Tree) := #[#[.node []]]
  for k in [:n] do
    let mut row := #[]
    for i in [:k+1] do
      for left in rows[i]?.getD #[] do
        for right in rows[k-i]?.getD #[] do
          row := row.push (Tree.node (left :: right.children))
    rows := rows.push row
  return rows

def shape : Tree → String
  | .node cs => "(" ++ String.join (cs.map shape) ++ ")"

end Map
end Noel.Tests.Execution
