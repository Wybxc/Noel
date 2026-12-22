import Examples.Closed

/-! A one-cell instance of the wipe counterexample from Fibered Separation Logic,
Example 5.14. Wipe tests a postcondition on the unit, regardless of input. -/
namespace Noel.Tests
open scoped Noel.Logic
open Noel.Cell Noel.Vault

private def emptyMemory : Good Memory := ⟨RA.unit,RA.unit_ok⟩

def wipe (P : Unit → Assertion Memory) : Assertion Memory :=
  Connectives.pure ((P ()).holds emptyMemory)

/-- The plain transformer accepts emp. Its frame-preserving core cannot agree. -/
theorem wipe_strict : Frame.core wipe ≠ wipe := by
  intro e
  let cell : Good Memory := ⟨⟨.unit, .one 0⟩, 0, Or.inl rfl, Or.inr rfl⟩
  let P : Unit → Assertion Memory := fun _ => Connectives.emp
  let R := Assertion.own cell.val
  have h : (wipe P ∗ₙ R).holds cell :=
    ⟨emptyMemory,cell,by
      change Extends (RA.op RA.unit cell.val) cell.val
      rw [RA.comm, RA.unit_r]
      exact extends_refl _, trivial, extends_refl _⟩
  have v := (Frame.fixed_iff wipe).mp e P R cell h
  change (Connectives.emp ∗ₙ R).holds emptyMemory at v
  have erased := (BI.emp_sep (P := R)).mp emptyMemory v
  obtain ⟨f,hf⟩ := erased
  have bad := congrArg Memory.view hf
  change Exclusive.merge (.one 0) f.view = .unit at bad
  cases hv : f.view <;> simp [hv, Exclusive.merge] at bad

end Noel.Tests
