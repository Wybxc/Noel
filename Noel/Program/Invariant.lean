import Noel.Program.Rules

/-! Atomic access for both program judgments. No assumption on the storage
model or the type of information revealed by opening a resource. -/
namespace Noel
open Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

/-- Open at E, run one operation at F and close at E. The opening chooses
x. The proof may inspect that x but must return the corresponding β x.
The linear closing capability stays in the frame of the operation. -/
theorem atomic_access {A B X : Type} [BI A] [MaskedUpdate A]
    {E F : CoPset} {α β : X → A} {R goal : A} {Q : B → A}
    (W : Frame.Transformer B A)
    (change : shift E F (W (fun v => shift F E (Q v))) ⊢ₙ goal)
    (carry : ∀ {P T : B → A} {S : A}, (∀ v, P v ∗ₙ S ⊢ₙ T v) → W P ∗ₙ S ⊢ₙ W T)
    (body : ∀ x, α x ∗ₙ R ⊢ₙ W (fun v => β x ∗ₙ Q v)) :
    shift E F (someOf fun x => α x ∗ₙ (β x -∗ₙ shift F E emp)) ∗ₙ R ⊢ₙ goal := by
  refine Complete.trans frame_right (Complete.trans (MaskedUpdate.mono ?_) change)
  refine Complete.trans BI.sep_exists_right.mp (BI.exists_elim fun x => ?_)
  let close := β x -∗ₙ shift F E emp
  have move : ((α x ∗ₙ close) ∗ₙ R) = ((α x ∗ₙ R) ∗ₙ close) := by ac_rfl
  refine Complete.trans move.to_bi.mp ?_
  refine Complete.trans (BI.sep_mono_left (body x)) (carry ?_)
  intro v
  have restore : ((β x ∗ₙ Q v) ∗ₙ close) = ((close ∗ₙ β x) ∗ₙ Q v) := by ac_rfl
  refine Complete.trans restore.to_bi.mp ?_
  refine Complete.trans (BI.sep_mono_left BI.wand_elim_left) ?_
  exact Complete.trans frame_right (MaskedUpdate.mono BI.emp_sep.mp)

end Noel
