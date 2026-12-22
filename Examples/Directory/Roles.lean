import Noel.Ghost.Agreement
import Examples.Closed

/-! Exercise two equal carriers at the same numeric name. Each library
mentions its own role. Neither library imports an instance for a layout. -/
namespace Noel.Registry
open Ghost
open Cell RA Connectives BasicUpdate
open scoped Noel.Logic

inductive TicketRole
inductive CountRole

abbrev owner (n : Nat) : Memory := ⟨.one n,.unit⟩
abbrev view (n : Nat) : Memory := ⟨.unit,.one n⟩
abbrev both (n : Nat) : Memory := ⟨.one n,.one n⟩

theorem full_valid (n : Nat) : valid (both n) := ⟨n,Or.inr rfl,Or.inr rfl⟩

theorem replaceFull (n m : Nat) : Changes (both n) (both m) := by
  intro f h
  have hf : f = unit := by
    obtain ⟨v,ha,hv⟩ := h
    change permits (Vault.Exclusive.merge (.one n) f.auth) v at ha
    change permits (Vault.Exclusive.merge (.one n) f.view) v at hv
    change f = ⟨.unit,.unit⟩
    cases f with
    | mk a b => cases a <;> cases b <;> simp_all [permits, Vault.Exclusive.merge]
  rw [hf,unit_r]
  exact full_valid m

section Counter
variable {U : Type} [RA U] [InG U CountRole Memory] (γ : Name CountRole)

theorem agree (i j : Nat) :
    own (U := U) γ (owner i) ∗ₙ own γ (view j) ⊢ₙ Connectives.pure (i = j) := by
  rw [own_op]
  refine Complete.trans (own_valid _ _) (BI.pure_spec.mpr (fun h _ => ?_))
  change valid (⟨.one i,.one j⟩ : Memory) at h
  obtain ⟨v,ha,hv⟩ := h
  change permits (.one i) v at ha
  change permits (.one j) v at hv
  simp [permits] at ha hv
  exact BI.pure_intro (ha.trans hv.symm)

theorem increment (i : Nat) :
    own (U := U) γ (owner i) ∗ₙ own γ (view i) ⊢ₙ
      upd (own γ (owner (i+1)) ∗ₙ own γ (view (i+1))) := by
  rw [own_op,own_op]
  exact own_update γ (replaceFull i (i+1))

end Counter

section Lock
variable {U : Type} [RA U] [InG U TicketRole Memory] (γ : Name TicketRole)

theorem exclusive :
    own (U := U) γ (view 1) ∗ₙ own γ (view 1) ⊢ₙ Connectives.pure False := by
  rw [own_op]
  refine Complete.trans (own_valid _ _) (BI.pure_spec.mpr (fun h _ => ?_))
  obtain ⟨_,_,no⟩ := h
  change Cell.permits .conflict _ at no
  simp [Cell.permits] at no

end Lock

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
