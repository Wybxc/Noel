import Noel.Vault.Formula
import Noel.Vault.Resource

/-! Tie one positive syntax to its resource interpretation. Invariant
storage itself works for any code type. -/
namespace Noel
open Iris.Std Connectives
open scoped Noel.Logic
open Vault

abbrev Ghost.Signature.User (s : Ghost.Signature) := s.Val (Formula s)

/-- Specifications are ordinary semantic assertions, including those
which will later be shared or stored. -/
abbrev iProp (s : Ghost.Signature) := Assertion (Res s.User (Formula s))

namespace Vault
variable {s : Ghost.Signature}

abbrev userOwn (x : s.User) : iProp s :=
  Assertion.own { (empty : Res s.User (Formula s)) with user := x }

def denote : Formula s → iProp s
  | .pure p => Connectives.pure p
  | .atom op args => userOwn (s.emit op args)
  | .conj p q => (denote p ∧ₙ denote q)
  | .disj p q => (denote p ∨ₙ denote q)
  | .sep p q => (denote p ∗ₙ denote q)
  | .wand p q => (denote p -∗ₙ denote q)
  | .persist p => box (denote p)
  | .all p => all fun n => denote (p n)
  | .ex p => someOf fun n => denote (p n)
  | .inv N c => someOf fun i =>
    Connectives.pure (i ∈ nclose N) ∗ₙ
      Assertion.own { (empty : Res s.User (Formula s)) with
        handles := fun j d => j = i ∧ d = c }

abbrev model (s : Ghost.Signature) := store (denote (s := s))

theorem model_valid (s : Ghost.Signature) : (model s).Valid := store_valid _

/-- Both directions require a spatial argument. This persistent conversion
can depend on information supplied at the time of publication. -/
def codec (P : iProp s) (c : Formula s) : iProp s :=
  box ((P -∗ₙ denote c) ∧ₙ (denote c -∗ₙ P))

end Vault

variable {s : Ghost.Signature}

/-- One assertion-level storage judgment. `Storable P H` says that H
suffices to choose a persistent conversion for P. Without a hypothesis
the conversion holds already at the unit and gives exact denotation. -/
class Storable (P : iProp s) (H : iProp s := emp) : Prop where
  choose : H ⊢ₙ someOf (codec P)

namespace Storable

theorem ofCode {P : iProp s} (c : Formula s) (hc : denote c = P) : Storable P where
  choose := by
    apply BI.witness c
    unfold codec
    rw [hc]
    have id : emp ⊢ₙ P -∗ₙ P := BI.wand_intro BI.emp_sep.mp
    exact BI.and_intro Complete.refl
      (Complete.trans Persistence.unit (Persistence.mono (BI.and_intro id id)))

/-- The empty support is precisely the case where a fixed code suffices. -/
theorem exact_iff {P : iProp s} : Storable P ↔ ∃ c, denote c = P := by
  constructor
  · intro p
    obtain ⟨_,⟨c,rfl⟩,hc⟩ := p.choose ⟨RA.unit, RA.unit_ok⟩ trivial
    have global : emp ⊢ₙ codec P c := by
      intro r _
      exact (codec P c).grow (r := ⟨RA.unit,RA.unit_ok⟩)
        ⟨r.val, (RA.comm _ _).trans (RA.unit_r _)⟩ hc
    have both : emp ⊢ₙ (P -∗ₙ denote c) ∧ₙ (denote c -∗ₙ P) :=
      Complete.trans global (BI.box_elim _)
    exact ⟨c, Complete.antisymm
      (Complete.trans BI.emp_sep.mpr (BI.wand_elim (Complete.trans both BI.and_elim_r)))
      (Complete.trans BI.emp_sep.mpr (BI.wand_elim (Complete.trans both BI.and_elim_l)))⟩
  · rintro ⟨c,h⟩
    exact ofCode c h

end Storable

namespace Vault

/-- A logical choice independent of elaboration. All uses must check
its interpretation. A fallback code grants no rights. -/
noncomputable def codeOf (P : iProp s) : Formula s := by
  classical
  exact if h : ∃ c, denote c = P then Classical.choose h else .pure False

theorem codeOf_spec (P : iProp s) [p : Storable P] : denote (codeOf P) = P := by
  have h := Storable.exact_iff.mp p
  unfold codeOf
  rw [dite_eq_left h]
  exact Classical.choose_spec h

instance storePure (p : Prop) : Storable (s := s) (Connectives.pure p) :=
  .ofCode (.pure p) rfl

instance storeEmp : Storable (s := s) emp :=
  .ofCode (.pure True) (BI.pure_eq_emp trivial)

instance storeAnd {P Q : iProp s} [Storable P] [Storable Q] :
    Storable (P ∧ₙ Q) :=
  .ofCode (.conj (codeOf P) (codeOf Q)) (by rw [denote,codeOf_spec,codeOf_spec])

instance storeOr {P Q : iProp s} [Storable P] [Storable Q] :
    Storable (P ∨ₙ Q) :=
  .ofCode (.disj (codeOf P) (codeOf Q)) (by rw [denote,codeOf_spec,codeOf_spec])

instance storeSep {P Q : iProp s} [Storable P] [Storable Q] :
    Storable (P ∗ₙ Q) :=
  .ofCode (.sep (codeOf P) (codeOf Q)) (by rw [denote,codeOf_spec,codeOf_spec])

instance storeWand {P Q : iProp s} [Storable P] [Storable Q] :
    Storable (P -∗ₙ Q) :=
  .ofCode (.wand (codeOf P) (codeOf Q)) (by rw [denote,codeOf_spec,codeOf_spec])

instance storeBox {P : iProp s} [Storable P] : Storable (box P) :=
  .ofCode (.persist (codeOf P)) (by rw [denote,codeOf_spec])

instance storeToken (N : Namespace) (c : Formula s) : Storable ((model s).token N c) :=
  .ofCode (.inv N c) rfl

instance storeAll {P : Nat → iProp s} [∀ n, Storable (P n)] : Storable (all P) :=
  .ofCode (.all (fun n => codeOf (P n))) (by
    rw [denote]
    exact congrArg all (funext fun n => codeOf_spec (P n)))

instance storeEx {P : Nat → iProp s} [∀ n, Storable (P n)] : Storable (someOf P) :=
  .ofCode (.ex (fun n => codeOf (P n))) (by
    rw [denote]
    exact congrArg someOf (funext fun n => codeOf_spec (P n)))

end Vault
end Noel
