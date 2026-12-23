import Noel.Ghost.Agreement
import Noel.Ghost.Heap

/-! Exercise two equal carriers at the same numeric name. Each library
mentions its own role. Neither library imports an instance for a layout. -/
namespace Noel.Registry
open Ghost
open RA Connectives BasicUpdate
open scoped Noel.Logic

inductive TicketRole
inductive CountRole

abbrev Ledger := Heap.Resource Nat Nat
abbrev entries (k n : Nat) : Heap.Map Nat Nat := Heap.Map.empty.set k (some n)
noncomputable abbrev view (n : Nat) : Ledger := Heap.fragment 0 1 n

theorem view_valid (n : Nat) : valid (view n) := by
  have ok := Heap.full_valid (h := entries 0 n) (l := 0) (v := n) (by simp [entries])
  rw [comm] at ok
  exact valid_left ok

theorem increment {s : Signature} [InG s CountRole Ledger] (γ : Name CountRole) (k i : Nat) :
    Heap.interp (s := s) γ (entries k i) ∗ₙ Heap.pointsTo γ k 1 i ⊢ₙ
      upd (Heap.interp γ (entries k (i+1)) ∗ₙ Heap.pointsTo γ k 1 (i+1)) := by
  have step := Heap.store (s := s) γ (h := entries k i) (l := k) (v := i)
    (by simp [entries]) (i+1)
  simp only [entries, Heap.Map.set_set] at step
  exact step

theorem exclusive {s : Signature} [InG s TicketRole Ledger] (γ : Name TicketRole) :
    own (s := s) γ (view 1) ∗ₙ own γ (view 1) ⊢ₙ Connectives.pure False :=
  Complete.trans (Heap.distinct (s := s) γ 0 0 (1 : Nat) 1)
    (BI.pure_spec.mpr fun h _ => False.elim (h rfl))

abbrev Base := bank TicketRole Ledger ⊕ᵍ bank CountRole Ledger

theorem sameIndex (k : Nat) :
    valid (op (component (s := Base) (⟨k⟩ : Name TicketRole) (view 1))
              (component (s := Base) (⟨k⟩ : Name CountRole) (view 1))) := by
  change valid (op (Bank.single k (view 1)) unit) ∧ valid (op unit (Bank.single k (view 1)))
  erw [unit_r,unit_left,Bank.single_valid]
  exact ⟨view_valid 1,view_valid 1⟩

inductive Uninstalled

example : True := by
  fail_if_success have _ := (inferInstance : InG Base Uninstalled Ledger)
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
