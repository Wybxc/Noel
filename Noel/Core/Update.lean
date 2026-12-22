import Noel.Core.Fiber

/-! A change of world in an arbitrary predicate fiber. Both endpoints vary
over the same parameter as the proposition and the protected frame. -/
namespace Noel.Fiber
open scoped Noel.Logic

variable {M A Γ Δ : Type} [BI A]

scoped instance basic [BasicUpdate A] : BasicUpdate (Pred Γ A) where
  upd P x := BasicUpdate.upd (P x)
  intro := fun _ => BasicUpdate.intro
  mono := fun h x => BasicUpdate.mono (h x)
  trans := fun _ => BasicUpdate.trans
  frame_right := fun _ => BasicUpdate.frame_right

theorem basic_pull [BasicUpdate A] (f : Δ → Γ) (P : Pred Γ A) :
    pull f (BasicUpdate.upd P) = BasicUpdate.upd (pull f P) := rfl

/-- A framed, composable update natural in the logical context.
M is the type of world indices. Reindexing never changes world on its own. -/
structure Update (M A : Type) [BI A] where
  run {Γ : Type} : (Γ → M) → (Γ → M) → Pred Γ A → Pred Γ A
  subst {Γ Δ : Type} (f : Δ → Γ) (E F : Γ → M) (P : Pred Γ A) :
    pull f (run E F P) = run (E ∘ f) (F ∘ f) (pull f P)
  mono {Γ : Type} {E F : Γ → M} {P Q : Pred Γ A} :
    (P ⊢ₙ Q) → run E F P ⊢ₙ run E F Q
  trans {Γ : Type} {E F G : Γ → M} {P : Pred Γ A} :
    run E F (run F G P) ⊢ₙ run E G P
  frame {Γ : Type} {E F : Γ → M} {P R : Pred Γ A} :
    run E F P ∗ₙ R ⊢ₙ run E F (P ∗ₙ R)

namespace Update
variable (U : Update M A)

/-- The closed view is evaluation in the terminal context. -/
def eval (E F : M) (P : A) : A :=
  U.run (fun _ : Unit => E) (fun _ => F) (fun _ => P) ()

theorem point (E F : Γ → M) (P : Pred Γ A) (x : Γ) :
    U.run E F P x = U.eval (E x) (F x) (P x) :=
  congrFun (U.subst (fun _ : Unit => x) E F P) ()

theorem eval_mono {E F : M} {P Q : A} (h : P ⊢ₙ Q) :
    U.eval E F P ⊢ₙ U.eval E F Q :=
  U.mono (E := fun _ : Unit => E) (F := fun _ => F)
    (P := fun _ => P) (Q := fun _ => Q) (fun _ => h) ()

theorem eval_frame {E F : M} {P R : A} :
    U.eval E F P ∗ₙ R ⊢ₙ U.eval E F (P ∗ₙ R) :=
  U.frame (E := fun _ : Unit => E) (F := fun _ => F)
    (P := fun _ => P) (R := fun _ => R) ()

theorem eval_trans {E F G : M} {P : A} :
    U.eval E F (U.eval F G P) ⊢ₙ U.eval E G P :=
  U.trans (E := fun _ : Unit => E) (F := fun _ => F)
    (G := fun _ => G) (P := fun _ => P) ()

section World
variable [BasicUpdate A]

/-- Consume the initial pool, run a basic update and restore the final pool.
The operations on both sides of the update are those of the entire fiber. -/
def worldShift (pool : M → A) (E F : Γ → M) (P : Pred Γ A) : Pred Γ A :=
  pull E pool -∗ₙ BasicUpdate.upd (pull F pool ∗ₙ P)

omit [BasicUpdate A] in
private theorem consume {P Q : A} :
    P ∗ₙ (P -∗ₙ Q) ⊢ₙ Q := Complete.trans BI.sep_symm (BI.wand_elim Complete.refl)

def world (pool : M → A) : Update M A where
  run := worldShift pool
  subst := by
    intro Γ Δ f E F P
    unfold worldShift
    rw [pull_wand, basic_pull, pull_sep]
    rfl
  mono := by
    intro Γ E F P Q h
    unfold worldShift
    exact BI.wand_right (BasicUpdate.mono (BI.sep_right h))
  trans := by
    intro Γ E F G P
    unfold worldShift
    apply BI.wand_right
    exact Complete.trans (BasicUpdate.mono consume) BasicUpdate.trans
  frame := by
    intro Γ E F P R
    unfold worldShift
    apply BI.wand_intro
    rw [BI.assoc, BI.comm (P := R), ← BI.assoc]
    exact Complete.trans (BI.sep_left (BI.wand_elim Complete.refl))
      (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.sep_assoc_l))

/-- A basic update leaves its pool untouched. -/
theorem basic_world (pool : M → A) (E : Γ → M) (P : Pred Γ A) :
    BasicUpdate.upd P ⊢ₙ (world pool).run E E P :=
  BI.wand_intro (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.sep_symm))

end World
end Update
end Noel.Fiber
