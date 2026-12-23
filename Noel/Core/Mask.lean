import Noel.Core.Update
import Jingle.BI.Mask

/-! The mask protocol is independent of both the store and the program logic. -/
namespace Noel
open scoped Noel.Logic
open Jingle.Std Connectives

export Jingle (MaskedUpdate)
namespace MaskedUpdate
export Jingle.MaskedUpdate (shift subset mono trans mask_frame_right_strong frame_right)
variable {A : Type} [BI A] [MaskedUpdate A] {E F : CoPset} {P : A}

/-- Reserve the right to restore the outer mask. -/
theorem reserve (h : F ⊆ E) : P ⊢ₙ shift E F (shift F E emp ∗ₙ P) :=
  Complete.trans BI.emp_sep.mpr
    (Complete.trans (BI.sep_left (subset h)) frame_right)

theorem intro : P ⊢ₙ shift E E P :=
  Complete.trans (reserve (E := E) (F := E) (fun _ h => h))
    (Complete.trans (mono frame_right) (Complete.trans trans (mono BI.emp_sep.mp)))

end MaskedUpdate
namespace Fiber
variable {Γ A : Type} [BI A] [MaskedUpdate A]

/-- Each branch can select its own pair of masks. -/
def masked (E F : Γ → CoPset) (P : Pred Γ A) : Pred Γ A :=
  fun x => MaskedUpdate.shift (E x) (F x) (P x)

theorem masked_subst {Δ : Type} (f : Δ → Γ) (E F : Γ → CoPset) (P : Pred Γ A) :
    pull f (masked E F P) = masked (E ∘ f) (F ∘ f) (pull f P) := rfl

theorem masked_mono {E F : Γ → CoPset} {P Q : Pred Γ A} (h : Below P Q) :
    Below (masked E F P) (masked E F Q) :=
  fun x => MaskedUpdate.mono (h x)

theorem masked_trans {E F G : Γ → CoPset} {P : Pred Γ A} :
    Below (masked E F (masked F G P)) (masked E G P) :=
  fun _ => MaskedUpdate.trans

theorem masked_frame {E F : Γ → CoPset} {P R : Pred Γ A} :
    Below (masked E F P ∗ₙ R) (masked E F (P ∗ₙ R)) :=
  fun _ => MaskedUpdate.frame_right

theorem mask_subset {E F : Γ → CoPset} (h : ∀ x, F x ⊆ E x) :
    Below (emp : Pred Γ A) (masked E F (masked F E emp)) :=
  fun x => MaskedUpdate.subset (h x)

theorem mask_frame {E F D : Γ → CoPset} (P : Pred Γ A) (h : ∀ x, E x ## D x) :
    Below (masked E F (fun x => Connectives.pure (F x ## D x) →ₙ P x))
      (masked (fun x => E x ∪ D x) (fun x => F x ∪ D x) P) :=
  fun x => MaskedUpdate.mask_frame_right_strong (h x)

end Fiber
end Noel
