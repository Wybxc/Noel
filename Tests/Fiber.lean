import Noel.Ghost.Heap
import Noel.Core.Frame

/-! A heap instance of the wipe counterexample from Fibered Separation Logic,
Example 5.14. Wipe tests a postcondition on the unit, regardless of input. -/
namespace Noel.Tests
open scoped Noel.Logic
open Ghost.Heap Vault

private abbrev Ledger := Resource Nat Nat

private def emptyResource : Good Ledger := ⟨RA.unit,RA.unit_ok⟩

def wipe (P : Unit → Assertion Ledger) : Assertion Ledger :=
  Connectives.pure ((P ()).holds emptyResource)

/-- The plain transformer accepts emp. Its frame-preserving core cannot agree. -/
theorem wipe_strict : Frame.core wipe ≠ wipe := by
  intro e
  let authorityResource : Good Ledger := ⟨authority .empty, authority_valid _⟩
  let P : Unit → Assertion Ledger := fun _ => Connectives.emp
  let R := Assertion.own authorityResource.val
  have h : (wipe P ∗ₙ R).holds authorityResource :=
    ⟨emptyResource,authorityResource,by
      change Extends (RA.op RA.unit authorityResource.val) authorityResource.val
      rw [RA.comm, RA.unit_r]
      exact extends_refl _, trivial, extends_refl _⟩
  have v := (Frame.fixed_iff wipe).mp e P R authorityResource h
  change (Connectives.emp ∗ₙ R).holds emptyResource at v
  have erased := (BI.emp_sep (P := R)).mp emptyResource v
  obtain ⟨f,hf⟩ := erased
  have bad := congrArg Resource.auth hf
  change Exclusive.merge (.one .empty) f.auth = .unit at bad
  cases hv : f.auth <;> simp [hv, Exclusive.merge] at bad

end Noel.Tests
