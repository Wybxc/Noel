import Noel.Program.Rules
import Noel.Vault.Invariant

/-! Access an invariant for one physical atomic step. -/
namespace Noel
open Iris.Std Connectives MaskedUpdate
open scoped Noel.Logic

/-- The body and its linear closing capability cannot escape the step. -/
theorem wp_access {L : Language} {A : Type} [BI A] [MaskedUpdate A] (w : World L A)
    {E F : CoPset} {I P R : A} {e : L.Expr} {Q : L.Val → A}
    (atomic : L.Atomic e)
    (access : I ⊢ₙ shift E F (P ∗ₙ (P -∗ₙ shift F E emp)))
    (body : P ∗ₙ R ⊢ₙ wp w F e (fun v => P ∗ₙ Q v)) :
    I ∗ₙ R ⊢ₙ wp w E e Q := by
  let close : A := P -∗ₙ shift F E emp
  have hPost : ∀ v, (P ∗ₙ Q v) ∗ₙ close ⊢ₙ shift F E (Q v) := by
    intro v
    have hEq : ((P ∗ₙ Q v) ∗ₙ close) = ((close ∗ₙ P) ∗ₙ Q v) := by ac_rfl
    refine Complete.trans (BI.entails_of_eq hEq) ?_
    refine Complete.trans (BI.sep_left (BI.wand_elim Complete.refl)) ?_
    refine Complete.trans
      (MaskedUpdate.frame_right (E := F) (F := E) (P := emp) (R := Q v)) ?_
    exact MaskedUpdate.mono BI.emp_sep.mp
  have hInside : P ∗ₙ close ∗ₙ R ⊢ₙ
      wp w F e (fun v => shift F E (Q v)) := by
    have hEq : (P ∗ₙ close ∗ₙ R) = ((P ∗ₙ R) ∗ₙ close) := by ac_rfl
    refine Complete.trans (BI.entails_of_eq hEq) ?_
    refine Complete.trans (BI.sep_mono body Complete.refl) ?_
    exact wp_post_frame w hPost
  have hEqIn : (((P ∗ₙ close) ∗ₙ R)) = (P ∗ₙ close ∗ₙ R) := by ac_rfl
  have hFinal : I ∗ₙ R ⊢ₙ
      shift E F (wp w F e (fun v => shift F E (Q v))) := by
    refine Complete.trans (BI.sep_left access (R := R)) ?_
    refine Complete.trans
      (MaskedUpdate.frame_right (E := E) (F := F)
        (P := P ∗ₙ close) (R := R)) ?_
    refine Complete.trans (MaskedUpdate.mono (BI.entails_of_eq hEqIn)) ?_
    exact MaskedUpdate.mono hInside
  exact Complete.trans hFinal (wp_atomic w atomic)

/-- An invariant may be opened for the duration of an atomic step.
No representation argument flows into the program logic. -/
theorem wp_inv {s : Ghost.Signature} {L : Language} (w : World L (iProp s))
    {N : Namespace} {E : CoPset} (sub : nclose N ⊆ E)
    (P : iProp s) {e : L.Expr} (a : L.Atomic e)
    (R : iProp s) (Q : L.Val → iProp s)
    (body : P ∗ₙ R ⊢ₙ wp w (E \ nclose N) e (fun v => P ∗ₙ Q v)) :
    inv N P ∗ₙ R ⊢ₙ wp w E e Q :=
  wp_access w a (inv_open sub P) body

end Noel
