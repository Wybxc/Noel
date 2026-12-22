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
  sorry -- GAP R6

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
