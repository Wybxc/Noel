import Noel.Program.Rules
import Noel.Vault.Update

/-! Access a represented invariant for one physical atomic step. -/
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

namespace Vault.Store
variable {U R : Type} [RA R] {L : Language}
variable (S : Store U R) (w : World L (Assertion R))

/-- For a statically represented row the library can name the assertion
directly. The same representation occurs in the token and in access. -/
theorem atomicInv (ok : S.Valid) {N : Namespace} {E : CoPset} (sub : nclose N ⊆ E)
    (P : Assertion R) [S.vault.Rep P] {e : L.Expr} (a : L.Atomic e)
    (R' : Assertion R) (Q : L.Val → Assertion R)
    (body : letI := S.updates
            P ∗ₙ R' ⊢ₙ wp w (E \ nclose N) e (fun v => P ∗ₙ Q v)) :
    letI := S.updates
    S.vault.inv N P ∗ₙ R' ⊢ₙ wp w E e Q := by
  letI := S.updates
  exact wp_access w a (S.access ok sub P) body

/-- A library already holding a code uses its exact interpretation witness. -/
theorem atomic (ok : S.Valid) {N : Namespace} {E : CoPset} (sub : nclose N ⊆ E)
    (c : Formula U) {e : L.Expr} (a : L.Atomic e) (R' : Assertion R) (Q : L.Val → Assertion R)
    (body : letI := S.updates
            S.vault.denote c ∗ₙ R' ⊢ₙ wp w (E \ nclose N) e (fun v => S.vault.denote c ∗ₙ Q v)) :
    letI := S.updates
    S.vault.token N c ∗ₙ R' ⊢ₙ wp w E e Q := by
  letI := S.updates
  letI : S.vault.Rep (S.vault.denote c) := ⟨c,rfl⟩
  exact S.atomicInv w ok sub (S.vault.denote c) a R' Q body

end Vault.Store
end Noel
