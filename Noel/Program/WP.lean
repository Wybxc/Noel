import Noel.Program.Step

/-! Partial and total correctness share one step operator over all queries. -/
namespace Noel
open Iris.Std Connectives MaskedUpdate
open scoped Noel.Logic

variable {L : Language} {A : Type} [BI A] [MaskedUpdate A] (w : World L A)

def wp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) : A :=
  FP.greatest (stepWP w) ⟨E, e, Φ⟩

def twp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) : A :=
  FP.least (stepWP w) ⟨E, e, Φ⟩

theorem wp_unfold (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    wp w E e Φ ⊣⊢ₙ stepWP w (FP.greatest (stepWP w)) ⟨E, e, Φ⟩ :=
  FP.unfoldGreatest (step_mono w) _

theorem wp_value (E : CoPset) (v : L.Val) (Φ : L.Val → A) :
    wp w E (L.ofVal v) Φ ⊣⊢ₙ shift E E (Φ v) := by
  rw [BI.equiv_iff.mpr (wp_unfold w E (L.ofVal v) Φ)]
  simp only [stepWP, L.to_of]
  exact ⟨BI.entails_refl, BI.entails_refl⟩

theorem twp_unfold (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    twp w E e Φ ⊣⊢ₙ stepWP w (FP.least (stepWP w)) ⟨E, e, Φ⟩ :=
  FP.unfoldLeast (step_mono w) _

theorem twp_value (E : CoPset) (v : L.Val) (Φ : L.Val → A) :
    twp w E (L.ofVal v) Φ ⊣⊢ₙ shift E E (Φ v) := by
  rw [BI.equiv_iff.mpr (twp_unfold w E (L.ofVal v) Φ)]
  simp only [stepWP, L.to_of]
  exact ⟨BI.entails_refl, BI.entails_refl⟩

theorem twp_implies_wp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    twp w E e Φ ⊢ₙ wp w E e Φ :=
  FP.leastBelowGreatest (step_mono w) _

end Noel
