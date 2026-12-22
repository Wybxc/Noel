import Examples.Closed
import Noel.Ghost.Ownership

/-! The same small algebra can occur at any number of names and roles.
No lemma in this file knows the layout of a complete program. -/
namespace Noel.Cell.Memory
open RA Ghost Connectives BasicUpdate
open scoped Noel.Logic

abbrev owner (n : Nat) : Memory := ⟨.one n,.unit⟩
abbrev fragment (n : Nat) : Memory := ⟨.unit,.one n⟩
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

variable {s : Signature} {Role : Type} [InG s Role Memory] (γ : Name Role)

theorem agree (i j : Nat) :
    own (s := s) γ (owner i) ∗ₙ own γ (fragment j) ⊢ₙ Connectives.pure (i = j) := by
  rw [own_op]
  refine Complete.trans (own_valid _ _) (BI.pure_spec.mpr (fun h _ => ?_))
  change valid (⟨.one i,.one j⟩ : Memory) at h
  obtain ⟨v,ha,hv⟩ := h
  change permits (.one i) v at ha
  change permits (.one j) v at hv
  simp [permits] at ha hv
  exact BI.pure_intro (ha.trans hv.symm)

theorem replace (i j : Nat) :
    own (s := s) γ (owner i) ∗ₙ own γ (fragment i) ⊢ₙ
      upd (own γ (owner j) ∗ₙ own γ (fragment j)) := by
  rw [own_op,own_op]
  exact own_update γ (replaceFull i j)

theorem exclusive (i j : Nat) :
    own (s := s) γ (fragment i) ∗ₙ own γ (fragment j) ⊢ₙ Connectives.pure False := by
  rw [own_op]
  refine Complete.trans (own_valid _ _) (BI.pure_spec.mpr (fun h _ => ?_))
  obtain ⟨_,_,no⟩ := h
  change Cell.permits .conflict _ at no
  simp [Cell.permits] at no

end Noel.Cell.Memory
