import Noel.Carol.Storage
import Noel.Carol.Tactics

namespace Noel.Tests
open Iris.BI Iris.Std Noel.Carol Ghost
open scoped Carol.Local

variable {s : Signature} {M R K : Type} [RA M] [InG s R M] [InG s K (Saved Nat)]
variable (γ : Name R) (k : Name K)

/-- Invariant tables admit alternative code types with no syntax interface. -/
example (M C : Type) [RA M] (read : C → Assertion (Vault.Res M C)) :
    (Vault.store read).Valid := Vault.store_valid read

/-- A structural store test from the public assertion syntax. -/
theorem storedContract (tag : Nat) (a : Nat → M) (P : Nat → iProp s) :
    Storable (□ ∀ n : Nat,
      (⌜n = tag⌝ ∧ savedPred k P) -∗ (own γ (a n) ∨ ∃ m, own γ (a m))) :=
  inferInstance

example (P : iProp s) (N : Namespace) :
    inv N (□ P) ⊢ |={⊤}=> □ P := by
  iintro #Hi
  iinv Hi with #H Hclose
  imod Hclose $$ H
  imodintro
  iframe #

section
variable {L : Language} (w : World L (iProp s))

example :
    library w => ∀ (e : L.Expr) (Φ : L.Val → iProp s),
      Storable (WP e { v => Φ v }) → Storable (WP e { v => Φ v }) := by
  wp_library
  intro e Φ
  fail_if_success have _ : Storable (WP e { v => Φ v }) := inferInstance
  fail_if_success have _ : Storable (TWP e { v => Φ v }) := inferInstance
  let nested : iProp s := ⌜True⌝ ∧ WP e { v => Φ v }
  fail_if_success have _ : Storable nested := inferInstance
  exact id
end

example {R : Type} [RA R] : True := by
  fail_if_success have _ : BILoeb (Assertion R) := inferInstance
  fail_if_success have _ : BILaterContractive (Assertion R) := inferInstance
  trivial

end Noel.Tests
