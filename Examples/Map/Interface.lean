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

theorem entry (m : MapOp) (t : Tree) :
    (lang m).PureStep (.copy t) (m .copy t.children) where
  nonvalue := rfl
  progress := fun _ => .enter
  unique := by
    intro s t s' fs h
    cases h
    exact ⟨rfl, rfl, rfl⟩

variable {m : MapOp} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable {w : World (lang m) A}

/-- The premise is re-usable. Its input R remains linear. -/
abbrev Callback (σ : Stage w) (f : Tree → Expr) (g : Tree → Tree) (R : A) : A :=
  iprop(□ ∀ x, SPEC[σ] { R } (f x) {{ y, ⌜y = g x⌝ ∗ R }})

/-- Both the callback and the operation use the same proof stage. -/
def MapSpec (m : MapOp) (w : World (lang m) A) : Prop :=
  ∀ (σ : Stage w) (f : Tree → Expr) (g : Tree → Tree) (R : A) (xs : List Tree),
    Callback σ f g R ∗ R ⊢ WP[σ] (m f xs) {{ t, ⌜t = Tree.node (xs.map g)⌝ ∗ R }}

end Noel.Traversal
