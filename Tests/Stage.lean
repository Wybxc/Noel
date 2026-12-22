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

variable [Persistence A] [Noel.Affine A]

/-- The tactic may enter a stage with a finished theorem. It has no
corresponding elimination that would leak the local callback. -/
example (σ : Canon.Stage w) :
    WP[w,E] e {{ Q }} ⊢ WP[σ,E] e {{ Q }} := by
  iintro H
  wp_apply H using [] as v Hq
  iexact Hq

example (σ : Canon.Stage w) :
    WP[σ,E] e {{ Q }} ∗ WP[w,E] e {{ Q }} ⊢ WP[w,E] e {{ Q }} := by
  iintro ⟨Hlocal,H⟩
  fail_if_success wp_apply Hlocal using [] as v Hq
  wp_apply H using [] as v Hq
  iexact Hq

example (p : L.Val → Prop) :
    (SPEC[w,E] { emp } e {{ v, ⌜p v⌝ }}) ⊢ WP[w,E] e {{ v, ⌜p v⌝ }} := by
  iintro H
  wp_apply H using [] as v %hp
  ipureintro
  exact hp

example [L.HasSeq] (k : L.Val → L.Expr) :
    WP[w,E] (w.seq e k) {{ Q }} ⊢ WP[w,E] (w.seq e k) {{ Q }} := by
  iintro H
  wp_apply H using [] as v Hq
  iexact Hq

end Noel.Tests.Stage
