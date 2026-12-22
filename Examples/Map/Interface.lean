import Noel.Carol.Tactics

/-! The machine takes a separately provided map implementation. Copy enters
that operation in one physical step. No assumption relates map to its result. -/
namespace Noel.Traversal
open Iris.BI Iris.Std Noel.Carol Noel.Canon

inductive Tree where
  | node (xs : List Tree)

def Tree.children : Tree → List Tree
  | .node xs => xs

inductive Expr where
  | ret (v : Tree)
  | copy (t : Tree)
  | seq (e : Expr) (k : Tree → Expr)

abbrev MapOp := (Tree → Expr) → List Tree → Expr

def asVal : Expr → Option Tree
  | .ret x => some x
  | _ => none

inductive Step (m : MapOp) : Expr → Unit → Expr → Unit → List Expr → Prop where
  | enter {t s} : Step m (.copy t) s (m .copy t.children) s []
  | move {e s t s' fs k} : Step m e s t s' fs → Step m (.seq e k) s (.seq t k) s' fs
  | resume {v k s} : Step m (.seq (.ret v) k) s (k v) s []

abbrev lang (m : MapOp) : Language where
  Expr := Expr
  Val := Tree
  State := Unit
  ofVal := .ret
  toVal := asVal
  step := Step m
  to_of := fun _ => rfl
  of_to := by
    intro e v h
    cases e <;> simp [asVal] at h
    rw [h]
  no_value_step := by intro _ _ _ _ _ h; cases h <;> rfl

instance sequencing (m : MapOp) : (lang m).HasSeq where
  seq := Expr.seq
  ctx k := {
    nonvalue := fun _ => rfl
    lift := fun h => Step.move h
    reflect := by
      intro e s t s' fs hn h
      cases h with
      | move h => exact ⟨_, rfl, h⟩
      | resume => contradiction
  }
  ret v k := {
    nonvalue := rfl
    progress := fun _ => Step.resume
    unique := by
      intro s t s' fs h
      cases h with
      | move h => cases h
      | resume => exact ⟨rfl, rfl, rfl⟩
  }

/-- Register the concrete constructor for Carol's evaluation search. -/
instance seqFrame {m : MapOp} {e : Expr} {k : Tree → Expr} :
    Language.EvalFrame (lang m) (.seq e k) e (fun x => .seq x k) k :=
  Language.EvalFrame.seq (L := lang m)

theorem entry (m : MapOp) (t : Tree) :
    (lang m).PureStep (.copy t) (m .copy t.children) where
  nonvalue := rfl
  progress := fun _ => .enter
  unique := by
    intro s t s' fs h
    cases h
    exact ⟨rfl, rfl, rfl⟩

open scoped Noel.Carol.Local

/-- The callback is reusable. Its input R remains linear. -/
abbrev Callback [c : Local.Logic] (f : Local.Val → Local.Expr)
    (g : Local.Val → Local.Val) (R : Local.Assertion) : Local.Assertion :=
  □ ∀ x, { R } (f x) { y => ⌜y = g x⌝ ∗ R }

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]

/-- The provider can be used in any stage. Both calls use that stage. -/
def MapSpec (m : MapOp) (w : World (lang m) A) : Prop :=
  ∀ (σ : Stage w) (f : Tree → Expr) (g : Tree → Tree) (R : A) (xs : List Tree),
    letI := Local.ofStage σ
    Callback f g R ∗ R ⊢ WP (m f xs) { t => ⌜t = Tree.node (xs.map g)⌝ ∗ R }

end Noel.Traversal
