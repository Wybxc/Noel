import Noel.Program.Step

/-! Partial and total correctness share one step operator over all queries. -/
namespace Noel
open Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

variable {L : Language} {A : Type} [BI A] [MaskedUpdate A] (w : World L A)

def wp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) : A :=
  FP.greatest (stepWP w) ⟨E, e, Φ⟩

def twp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) : A :=
  FP.least (stepWP w) ⟨E, e, Φ⟩

/-- Return is determined by the step clause, independently of the extremum. -/
theorem step_value (X : Family L A) (E : CoPset) (v : L.Val) (Φ : L.Val → A) :
    stepWP w X ⟨E, L.ofVal v, Φ⟩ = shift E E (Φ v) := by
  simp only [stepWP, L.to_of]

theorem wp_unfold (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    wp w E e Φ ⊣⊢ₙ stepWP w (FP.greatest (stepWP w)) ⟨E, e, Φ⟩ :=
  FP.unfoldGreatest (step_mono w) _

theorem wp_value (E : CoPset) (v : L.Val) (Φ : L.Val → A) :
    wp w E (L.ofVal v) Φ ⊣⊢ₙ shift E E (Φ v) := by
  apply BI.equiv_iff.mp
  exact (BI.equiv_iff.mpr (wp_unfold w E (L.ofVal v) Φ)).trans (step_value w _ E v Φ)

theorem twp_unfold (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    twp w E e Φ ⊣⊢ₙ stepWP w (FP.least (stepWP w)) ⟨E, e, Φ⟩ :=
  FP.unfoldLeast (step_mono w) _

theorem twp_value (E : CoPset) (v : L.Val) (Φ : L.Val → A) :
    twp w E (L.ofVal v) Φ ⊣⊢ₙ shift E E (Φ v) := by
  apply BI.equiv_iff.mp
  exact (BI.equiv_iff.mpr (twp_unfold w E (L.ofVal v) Φ)).trans (step_value w _ E v Φ)

theorem twp_implies_wp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    twp w E e Φ ⊢ₙ wp w E e Φ :=
  FP.leastBelowGreatest (step_mono w) _

end Noel
