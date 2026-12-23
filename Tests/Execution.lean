import Examples.Map
import Examples.HeapLang.Linked
import Examples.HeapLang.Atomic
import Examples.HeapLang.Cells

/-! Each generated move carries the physical HeapLang proof. We explore all
thread schedules up to the supplied depth under one fresh-address policy.
The WP proofs remain quantified over every legal choice of address. -/
namespace Noel.Tests.Execution
open HeapLang

/-- The generator keeps an executable bound in addition to the extensional
map. This bound is private to the test runner. -/
structure Store where
  heap : State
  next : Nat
  clear : ∀ k, next ≤ k → heap.lookup k = none

def Store.empty : Store := ⟨.empty, 0, fun _ _ => rfl⟩

def Store.write (s : Store) (l : Nat) (v : Option Val) : Store where
  heap := s.heap.set l v
  next := max s.next (l+1)
  clear := by
    intro k hk
    rw [Ghost.Heap.Map.lookup_set_ne _ _ _ (by omega)]
    exact s.clear k (by omega)

inductive Event where
  | silent
  | call (tag : Nat) (env x : Val)
  | alloc (l : Nat) (v : Val)
  | load (l : Nat) (v : Val)
  | store (l : Nat) (old new : Val)
  | free (l : Nat)
  | cas (l : Nat) (seen old new : Val)
  | fork
  deriving Repr, BEq

structure Move (ρ : Code) (e : Expr) (s : Store) where
  residual : Expr
  store : Store
  children : List Expr
  event : Event
  step : Step ρ e s.heap residual store.heap children

def moves (ρ : Code) (s : Store) : (e : Expr) → List (Move ρ e s)
  | .call (.closure f c) x =>
    match h : ρ f c x with
    | none => []
    | some b => [⟨b,s,[],.call f c x,.enter h⟩]
  | .alloc v => [⟨.ret (.loc s.next),s.write s.next (some v),[],.alloc s.next v,
      .alloc (s.clear _ (Nat.le_refl _))⟩]
  | .load (.loc l) =>
    match h : s.heap.lookup l with
    | none => []
    | some v => [⟨.ret v,s,[],.load l v,.load h⟩]
  | .store (.loc l) u =>
    match h : s.heap.lookup l with
    | none => []
    | some v => [⟨.ret .unit,s.write l (some u),[],.store l v u,.store h⟩]
  | .free (.loc l) =>
    match h : s.heap.lookup l with
    | none => []
    | some _ => [⟨.ret .unit,s.write l none,[],.free l,.free h⟩]
  | .cas (.loc l) old new =>
    match h : s.heap.lookup l with
    | none => []
    | some v => [⟨.ret v,if v = old then s.write l (some new) else s,[],.cas l v old new,
        by rw [apply_ite Store.heap]; exact Step.cas h⟩]
  | .fork c => [⟨.ret .unit,s,[c],.fork,.fork⟩]
  | .seq (.ret v) k => [⟨k v,s,[],.silent,.resume⟩]
  | .seq e k =>
    (moves ρ s e).map fun m =>
      ⟨.seq m.residual k,m.store,m.children,m.event,.move m.step⟩
  | _ => []

/-- A self-reference with an unchanged positive argument has an actual
three-step cycle in the same code table as the other linked programs. -/
theorem cycle (l n : Nat) (h : State) :
    let ρ := Linked.code Nat.succ
    let f := Val.closure 1 (.loc l)
    let s := h.set l (some f)
    let x := n + 1
    let k : Val → Expr := fun g => .call g (.nat x)
    Step ρ (Landin.dispatch (.loc l) x) s (.seq (.ret f) k) s [] ∧
    Step ρ (.seq (.ret f) k) s (.call f (.nat x)) s [] ∧
    Step ρ (.call f (.nat x)) s (Landin.dispatch (.loc l) x) s [] :=
  ⟨.move (.load (h.lookup_set l _)),.resume,.enter rfl⟩

structure Action where
  tid : Nat
  event : Event
  deriving Repr

structure Choice (ρ : Code) (ts : List Expr) (s : Store) where
  pool : List Expr
  store : Store
  action : Action
  step : (lang ρ).PoolStep ts s.heap pool store.heap

/-- Keep the thread order fixed and append the spawn list, just as in
`Language.PoolStep.schedule`. A stuck thread invalidates the entire prefix. -/
def choices (ρ : Code) (s : Store) (pre : List Expr) :
    (ts : List Expr) → Option (List (Choice ρ (pre ++ ts) s))
  | [] => some []
  | e :: rest => do
    let ms := moves ρ s e
    if (asVal e).isNone && ms.isEmpty then failure
    let here : List (Choice ρ (pre ++ e :: rest) s) := ms.map fun m =>
      ⟨(pre ++ m.residual :: rest) ++ m.children, m.store,
        ⟨pre.length,m.event⟩, .schedule (L := lang ρ) pre rest m.step⟩
    let tail ← choices ρ s (pre ++ [e]) rest
    return here ++ (by simpa only [List.append_assoc,List.singleton_append] using tail)

inductive Stop where
  | finished (vs : List Val)
  | blocked
  | cutoff
  deriving Repr, BEq

structure Run where
  stop : Stop
  store : Store
  trace : List Action

/-- A cutoff is a live prefix, never a successful execution. Empty queues
of choices are final only after the stuck-thread check in `choices`. -/
def explore (ρ : Code) : Nat → List Expr → Store → List Action → List Run
  | fuel, ts, s, acc =>
    match choices ρ s [] ts with
    | none => [⟨.blocked,s,acc.reverse⟩]
    | some [] => [⟨.finished (ts.filterMap asVal),s,acc.reverse⟩]
    | some next =>
      match fuel with
      | 0 => [⟨.cutoff,s,acc.reverse⟩]
      | n+1 => next.flatMap fun d => explore ρ n d.pool d.store (d.action :: acc)

/-- Both calls forward the first result and preserve the initial heap. -/
theorem twiceTrace (f x : Nat) (s : Store) :
    let ρ : Code := fun _ _ v => some (.ret (match v with
      | .nat n => .nat (n+1)
      | w => w))
    let g := Val.closure f .unit
    let runs := explore ρ 3 [.seq (.call g (.nat x)) (.call g)] s []
    runs.map (fun r => (r.trace.map (·.event), r.stop, r.store)) =
      [([.call f .unit (.nat x), .silent, .call f .unit (.nat (x+1))],
        .finished [.nat (x+2)], s)] := rfl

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
