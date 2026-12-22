import Examples.Twice

namespace Noel.Examples
open Iris.BI Iris.Std Noel.Carol
variable {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World L A) (f : L.Val → L.Expr) (P : L.Val → A)

theorem returns (E : CoPset) (x : L.Val) :
    P x ⊢ WP[w,E] (L.ofVal x) {{ v, P v }} := by
  iintro Hx
  wp_ret
  iexact Hx

theorem framed (e : L.Expr) (R : A) :
    WP[w] e {{ P }} ∗ R ⊢ WP[w] e {{ v, P v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply wp_frame
  iframe

theorem totalFramed (e : L.Expr) (R : A) :
    TWP[w] e {{ P }} ∗ R ⊢ TWP[w] e {{ v, P v ∗ R }} := by
  iintro ⟨H, HR⟩
  iapply twp_frame
  iframe

variable [L.HasSeq]
example [Noel.Affine A] (R : A) (x : L.Val) :
    letI := Local.ofWorld w
    Preserves f P ∗ P x ∗ R ⊢ WP[w] (w.seq (f x) f) {{ y, P y }} := by
  letI := Local.ofWorld w
  iintro ⟨#Hf, Hx, HR⟩
  fail_if_success wp_apply Hf using [Hx Hx] as y Hy
  fail_if_success wp_apply Hf using [HR] as y Hy
  wp_apply Hf using [Hx] as y Hy
  fail_if_success iclear Hx
  iclear HR
  iapply Hf
  iexact Hy

example (R : A) (x : L.Val) :
    (SPEC[w] { P x ∗ R } (f x) {{ v, P v ∗ R }}) ∗ P x ∗ R ⊢
        WP[w] (f x) {{ y, P y ∗ R }} := by
  iintro ⟨Honce, Hx, HR⟩
  wp_apply Honce using [Hx HR] as y ⟨Hy, HR⟩
  fail_if_success iclear Honce
  iframe

end Noel.Examples
