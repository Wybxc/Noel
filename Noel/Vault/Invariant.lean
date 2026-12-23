import Noel.Vault.Storage
import Noel.Vault.Update

/-! Invariants are indexed by semantic assertions. The chosen code and
its conversion are private to the handle. Only allocation needs storage
evidence, including when opening inside a different proof environment. -/
namespace Noel
open Jingle.Std Connectives Vault MaskedUpdate
open scoped Noel.Logic

variable {s : Ghost.Signature}

instance modelUpdates : MaskedUpdate (iProp s) := (model s).updates

theorem basic_to_shift {P : iProp s} {E : CoPset} :
    BasicUpdate.upd P ⊢ₙ shift E E P :=
  BI.wand_intro (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.sep_symm))

def inv (N : Namespace) (P : iProp s) : iProp s :=
  box (someOf fun c => codec P c ∗ₙ (model s).token N c)

private theorem keepBox (P : iProp s) : box P ⊢ₙ Persistence.keep (box P) :=
  Complete.trans (BI.and_intro (Complete.trans BI.and_elim_l Persistence.unit)
    (Complete.trans BI.and_elim_r Persistence.idem)) Persistence.conj

theorem inv_persist (N : Namespace) (P : iProp s) : inv N P ⊢ₙ box (inv N P) :=
  BI.and_intro BIAffine.drop (keepBox _)

instance storeInv (N : Namespace) (P : iProp s) : Storable (inv N P) (inv N P) :=
  fromBox _

/-- Allocate from an initial state of the body, for example the free
branch of a lock. Its other states must be interpretable on future visits. -/
theorem inv_alloc_from (E : CoPset) (N : Namespace) (P : iProp s)
    {H : iProp s} [Storable P H] (init : H ⊢ₙ P) :
    H ⊢ₙ shift E E (inv N P) := by
  refine Complete.trans (pack init) (BI.some_elim ?_)
  intro c
  have put : denote c ⊢ₙ shift E E (box ((model s).token N c)) :=
    (model s).install (model_valid s) E N c
  refine Complete.trans BI.sep_symm (Complete.trans (BI.sep_left put) ?_)
  refine Complete.trans MaskedUpdate.frame_right (MaskedUpdate.mono ?_)
  refine BI.and_intro BIAffine.drop (Complete.trans BI.sep_symm ?_)
  refine Complete.trans (BI.sep_mono (keepBox _) BI.and_elim_r) ?_
  exact Complete.trans (BI.keep_sep _ _)
    (Persistence.mono (BI.some_intro (F := fun d => codec P d ∗ₙ (model s).token N d) c))

theorem inv_alloc (E : CoPset) (N : Namespace) (P : iProp s) [Storable P P] :
    P ⊢ₙ shift E E (inv N P) :=
  inv_alloc_from E N P Complete.refl

private theorem decode (P : iProp s) (c : Formula s) (R : iProp s) :
    (denote c ∗ₙ (denote c -∗ₙ R)) ∗ₙ codec P c ⊢ₙ P ∗ₙ (P -∗ₙ R) := by
  refine Complete.trans (BI.sep_right (BI.box_dup _)) ?_
  refine Complete.trans BI.sep_symm (Complete.trans BI.sep_perm4 ?_)
  apply BI.sep_mono
  · exact BI.wand_elim (Complete.trans (BI.box_elim _) BI.and_elim_r)
  · apply BI.wand_intro
    rw [BI.sep_rotate]
    exact Complete.trans (BI.sep_left (BI.wand_elim (Complete.trans (BI.box_elim _)
      BI.and_elim_l))) (Complete.trans BI.sep_symm (BI.wand_elim Complete.refl))

/-- Opening recovers the same P and one linear obligation to restore P. -/
theorem inv_open {E : CoPset} {N : Namespace} (sub : nclose N ⊆ E) (P : iProp s) :
    inv N P ⊢ₙ shift E (E \ nclose N)
      (P ∗ₙ (P -∗ₙ shift (E \ nclose N) E emp)) := by
  refine Complete.trans (BI.box_elim _) (BI.some_elim ?_)
  intro c
  have take : (model s).token N c ⊢ₙ shift E (E \ nclose N)
      (denote c ∗ₙ (denote c -∗ₙ shift (E \ nclose N) E emp)) :=
    (model s).access (model_valid s) sub c
  refine Complete.trans BI.sep_symm (Complete.trans (BI.sep_left take) ?_)
  exact Complete.trans MaskedUpdate.frame_right (MaskedUpdate.mono (decode _ _ _))

end Noel
