import Noel.Ghost.Agreement
import Examples.Shared.Memory

/-! Exercise two equal carriers at the same numeric name. Each library
mentions its own role. Neither library imports an instance for a layout. -/
namespace Noel.Registry
open Ghost
open Cell RA Connectives BasicUpdate
open scoped Noel.Logic

inductive TicketRole
inductive CountRole

abbrev view := Memory.fragment

theorem increment {U : Type} [RA U] [InG U CountRole Memory] (γ : Name CountRole) (i : Nat) :
    own (U := U) γ (Memory.owner i) ∗ₙ own γ (view i) ⊢ₙ
      upd (own γ (Memory.owner (i+1)) ∗ₙ own γ (view (i+1))) :=
  Memory.replace γ i (i+1)

theorem exclusive {U : Type} [RA U] [InG U TicketRole Memory] (γ : Name TicketRole) :
    own (U := U) γ (view 1) ∗ₙ own γ (view 1) ⊢ₙ Connectives.pure False :=
  Memory.exclusive γ 1 1

abbrev Base := Bank Memory ⊗ᵍ Bank Memory
scoped instance : InG Base TicketRole Memory := ⟨SubG.left _ _⟩
scoped instance : InG Base CountRole Memory := ⟨SubG.right _ _⟩

theorem sameIndex (k : Nat) :
    valid (op ((InG.route (U := Base) (Role := TicketRole) (M := Memory)).put (Bank.single k (view 1)))
              ((InG.route (U := Base) (Role := CountRole) (M := Memory)).put (Bank.single k (view 1)))) := by
  change valid (op (Bank.single k (view 1)) unit) ∧ valid (op unit (Bank.single k (view 1)))
  rw [unit_r,unit_left,Bank.single_valid]
  exact ⟨⟨1,Or.inl rfl,Or.inr rfl⟩,⟨1,Or.inl rfl,Or.inr rfl⟩⟩

inductive Uninstalled

example : True := by
  fail_if_success have _ := (inferInstance : InG Base Uninstalled Memory)
  fail_if_success have _ : Name CountRole := (⟨0⟩ : Name TicketRole)
  trivial

/- Counterexample to a tempting implementation. In a group the support
of a product need not contain the support of a factor. -/
private def finiteNonzero (f : Nat → Bool) := ∃ n, ∀ i, n ≤ i → f i = false

theorem cancellation :
    finiteNonzero (fun _ => true ^^ true) ∧ ¬ finiteNonzero (fun _ => true) := by
  refine ⟨⟨0,fun _ _ => rfl⟩,?_⟩
  rintro ⟨n,h⟩
  exact Bool.noConfusion (h n (Nat.le_refl n))

end Noel.Registry
