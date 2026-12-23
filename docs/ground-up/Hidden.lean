import Examples.HeapLang.Once.Store

/- An alternative to Once.Store.shared for Noel from the Ground Up.
   The implemented slot hides P outside the invariant. Here the occupied
   branch itself quantifies over assertions. The receipt lets us represent
   this branch without an assertion binder in the formula language. -/

namespace Noel.HeapLang.Paper
open Ghost Jingle.BI Jingle.Std Carol Once.Store
open scoped Carol.Local

variable [m : Model] [InG resources Key (Saved Unit)]
variable (k : Name Key) (a f : Val) (P : PropH)

abbrev occupiedBySome : PropH := ∃ Q, full k a f Q

/-- The name fixes the witness on every future use of the conversion. -/
theorem pin :
    □ saved k P ⊢ □ ((occupiedBySome k a f -∗ full k a f P) ∧
      (full k a f P -∗ occupiedBySome k a f)) := by
  iintro #Hp
  imodintro
  isplit
  · iintro ⟨%Q, Ha, Hq, HQ⟩
    ihave Heq := saved_agree k P Q $$ [$Hp $Hq]
    icases Heq with %e
    subst Q
    iunfold full
    iframe ∗ #
  · iintro H
    iexists P
    iexact H

/-- The occupied branch has a supported representation even for abstract P.
    The exact representation of P follows from the receipt. -/
theorem storeOccupied : Storable (occupiedBySome k a f) (□ saved k P) where
  choose := by
    have ok : □ saved k P ⊢ ⌜Storable P⌝ :=
      Complete.trans BI.intuitionistically_elim (saved_storable k P)
    refine BI.pure_elim _ ok fun h => ?_
    letI : Storable P := h
    obtain ⟨c, hc⟩ := Storable.exact_iff.mp (inferInstance : Storable (full k a f P))
    apply BI.exists_intro_trans c
    unfold Vault.codec
    rw [hc]
    exact pin k a f P

abbrev hiddenRow : PropH := occupiedBySome k a f ∨ a ↦ Val.unit

theorem storeRow : Storable (hiddenRow k a f) (□ saved k P) := by
  letI := storeOccupied k a f P
  unfold hiddenRow
  exact Vault.storeOr

/-- Installation also needs the resources in the occupied branch. -/
theorem installHidden :
    full k a f P ⊢ |={⊤}=> inv ns (hiddenRow k a f) := by
  have support : full k a f P ⊢ □ saved k P := by
    iintro ⟨_, #H, _⟩
    iframe #
  letI := storeRow k a f P
  letI := Vault.weaken (P := hiddenRow k a f) support
  apply inv_alloc_from
  iintro H
  ileft
  iexists P
  iexact H

#print axioms pin
#print axioms storeOccupied
#print axioms storeRow
#print axioms installHidden

end Noel.HeapLang.Paper
