import Noel.Core.Update
import Iris.Std.CoPset

/-! The mask protocol is independent of both the store and the program logic. -/
namespace Noel
open scoped Noel.Logic
open Iris.Std Connectives

class MaskedUpdate (A : Type) [BI A] where
  shift : CoPset → CoPset → A → A
  subset {E F : CoPset} : F ⊆ E → emp ⊢ₙ shift E F (shift F E emp)
  mono {E F : CoPset} {P Q : A} : (P ⊢ₙ Q) → shift E F P ⊢ₙ shift E F Q
  trans {E F G : CoPset} {P : A} : shift E F (shift F G P) ⊢ₙ shift E G P
  mask_frame_right_strong {E F D : CoPset} {P : A} :
    E ## D → shift E F (Connectives.pure (F ## D) →ₙ P) ⊢ₙ shift (E ∪ D) (F ∪ D) P
  frame_right {E F : CoPset} {P R : A} : shift E F P ∗ₙ R ⊢ₙ shift E F (P ∗ₙ R)

namespace MaskedUpdate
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

/-- Extend the existing model dictionary to varying mask pairs. -/
def masked (A : Type) [BI A] [MaskedUpdate A] : Update CoPset A where
  run E F P x := MaskedUpdate.shift (E x) (F x) (P x)
  subst := fun _ _ _ _ => rfl
  mono := fun h x => MaskedUpdate.mono (h x)
  trans := fun _ => MaskedUpdate.trans
  frame := fun _ => MaskedUpdate.frame_right

theorem mask_subset {E F : Γ → CoPset} (h : ∀ x, F x ⊆ E x) :
    Below emp ((masked A).run E F ((masked A).run F E emp)) :=
  fun x => MaskedUpdate.subset (h x)

theorem mask_frame {E F D : Γ → CoPset} (P : Pred Γ A) (h : ∀ x, E x ## D x) :
    Below ((masked A).run E F (fun x => Connectives.pure (F x ## D x) →ₙ P x))
      ((masked A).run (fun x => E x ∪ D x) (fun x => F x ∪ D x) P) :=
  fun x => MaskedUpdate.mask_frame_right_strong (h x)

end Fiber
end Noel
