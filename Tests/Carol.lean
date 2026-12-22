import Examples.Twice

namespace Noel.Examples
open Iris.BI Iris.Std Noel.Carol
open Noel.Carol.Local

variable [c : Logic] (f : Val → Expr) (P : Val → Local.Assertion)

theorem returns (E : CoPset) (x : Val) :
    P x ⊢ WP (c.lang.ofVal x) @ E { v => P v } := by
  iintro Hx
  wp_ret
  iexact Hx

/-- Test the ordinary frame rule directly, independently of staged sequencing. -/
theorem framed (e : Expr) (R : Local.Assertion) :
    letI := ofWorld c.world
    WP e { v => P v } ∗ R ⊢ WP e { v => P v ∗ R } := by
  letI := ofWorld c.world
  iintro ⟨H, HR⟩
  iapply wp_frame
  iframe

theorem totalFramed (e : Expr) (R : Local.Assertion) :
    TWP e { v => P v } ∗ R ⊢ TWP e { v => P v ∗ R } := by
  iintro ⟨H, HR⟩
  iapply twp_frame
  iframe

variable [c.lang.HasSeq]
example [Noel.Affine Local.Assertion] (R : Local.Assertion) (x : Val) :
    Preserves f P ∗ P x ∗ R ⊢ WP (seq (f x) f) { y => P y } := by
  iintro ⟨#Hf, Hx, HR⟩
  fail_if_success wp_apply Hf using [Hx Hx] as y Hy
  fail_if_success wp_apply Hf using [HR] as y Hy
  wp_apply Hf using [Hx] as y Hy
  fail_if_success iclear Hx
  iclear HR
  iapply Hf
  iexact Hy

example (R : Local.Assertion) (x : Val) :
    ({ P x ∗ R } (f x) { v => P v ∗ R }) ∗ P x ∗ R ⊢
        WP (f x) { y => P y ∗ R } := by
  iintro ⟨Honce, Hx, HR⟩
  wp_apply Honce using [Hx HR] as y ⟨Hy, HR⟩
  fail_if_success iclear Honce
  iframe

end Noel.Examples
