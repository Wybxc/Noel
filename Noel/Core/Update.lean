import Noel.Core.Fiber

/-! A change of world consumes one pool and re-establishes another.
The same definition works in every BI with a basic update, including a family. -/
namespace Noel
open scoped Noel.Logic

variable {M A : Type} [BI A] [BasicUpdate A]

def worldShift (pool : M → A) (E F : M) (P : A) : A :=
  pool E -∗ₙ BasicUpdate.upd (pool F ∗ₙ P)

namespace worldShift
variable (pool : M → A) {E F G : M} {P Q R : A}

theorem mono (h : P ⊢ₙ Q) : worldShift pool E F P ⊢ₙ worldShift pool E F Q :=
  BI.wand_mono_right (BasicUpdate.mono (BI.sep_mono_right h))

theorem trans : worldShift pool E F (worldShift pool F G P) ⊢ₙ worldShift pool E G P :=
  BI.wand_mono_right (Complete.trans (BasicUpdate.mono
    BI.wand_elim_right) BasicUpdate.trans)

theorem frame_right : worldShift pool E F P ∗ₙ R ⊢ₙ worldShift pool E F (P ∗ₙ R) := by
  apply BI.wand_intro
  rw [BI.sep_assoc.to_eq, (BI.sep_comm (P := R)).to_eq, ← BI.sep_assoc.to_eq]
  exact Complete.trans (BI.sep_mono_left BI.wand_elim_left)
    (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.sep_assoc_l))

theorem basic : BasicUpdate.upd P ⊢ₙ worldShift pool E E P :=
  BI.wand_intro (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.sep_symm))

end worldShift

namespace Fiber
variable {Γ Δ : Type}

scoped instance basic : BasicUpdate (Pred Γ A) where
  upd P x := BasicUpdate.upd (P x)
  intro := fun _ => BasicUpdate.intro
  mono := fun h x => BasicUpdate.mono (h x)
  trans := fun _ => BasicUpdate.trans
  frame_right := fun _ => BasicUpdate.frame_right

theorem basic_pull (f : Δ → Γ) (P : Pred Γ A) :
    pull f (BasicUpdate.upd P) = BasicUpdate.upd (pull f P) := rfl

/-- Only the masks and the predicate change when selecting a parameter. -/
theorem world_subst (pool : M → A) (f : Δ → Γ) (E F : Γ → M) (P : Pred Γ A) :
    pull f (worldShift (fun m => pull m pool) E F P) =
      worldShift (fun m => pull m pool) (E ∘ f) (F ∘ f) (pull f P) := rfl

end Fiber
end Noel
