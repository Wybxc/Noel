import Examples.Map.Interface

namespace Noel.Tests.Stage
open Iris.BI Iris.Std Noel.Carol Noel.Canon
open scoped Noel.Logic
variable {L : Language} {A : Type} [Noel.BI A] [MaskedUpdate A]
variable (w : World L A) (E : CoPset) (e : L.Expr) (Q : L.Val → A)

theorem closed :
    WP[Canon.Stage.closed (w := w), E] e {{ Q }} = WP[w,E] e {{ Q }} := rfl

/-- A local assumption is neither evidence of a step nor an ordinary WP. -/
example (S : Family L A) :
    WP[w,E] e {{ Q }} ⊢ₙ WP[Canon.Stage.under (w := w) S,E] e {{ Q }} := by
  fail_if_success have _ : WP[Canon.Stage.under (w := w) S,E] e {{ Q }} ⊢ₙ
      WP[w,E] e {{ Q }} := Complete.refl
  fail_if_success have _ : WP[Canon.Stage.under (w := w) S,E] e {{ Q }} ⊢ₙ
      (stepWP w (sat w S) ⟨E,e,Q⟩) := Complete.refl
  exact Canon.Stage.known _

end Noel.Tests.Stage
