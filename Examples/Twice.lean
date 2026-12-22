import Noel.Carol.Tactics

/-! The callback is unknown. Callers need no registry or code representation. -/
namespace Noel.Examples
open Iris.BI Noel.Carol Noel.Carol.Local

variable [c : Logic]

/-- If a call returns, its result satisfies the predicate. -/
abbrev Preserves (f : Val → Expr) (P : Val → Local.Assertion) : Local.Assertion :=
  □ ∀ x, { P x } (f x) { y => P y }

variable (f : Val → Expr) (P : Val → Local.Assertion) [c.lang.HasSeq]

/-- This variant exposes the exact premise without using the unfinished rules. -/
theorem twiceUnder
    (cut : ∀ {e : Expr} {k : Val → Expr} {p q : Val → Local.Assertion},
      WP e { v => p v } ∗ (∀ v, p v -∗ WP (k v) { r => q r }) ⊢ WP (seq e k) { v => q v })
    (x : Val) :
    Preserves f P ∗ P x ⊢ WP (f (f x)) { y => P y } := by
  iintro ⟨#Hf, Hx⟩
  iapply cut
  isplitl [Hx]
  · iapply Hf
    iexact Hx
  · iintro %y Hy
    iapply Hf
    iexact Hy

/-- The ordinary client depends on the pending bind proof R2 via Stage.focus. -/
theorem twice (x : Val) :
    Preserves f P ∗ P x ⊢ WP (f (f x)) { y => P y } := by
  iintro ⟨#Hf, Hx⟩
  wp_apply Hf using [Hx] as y Hy
  iapply Hf
  iexact Hy

/-- The same two calls preserve an arbitrary spatial frame. -/
theorem twice_frame (x : Val) (R : Local.Assertion) :
    Preserves f P ∗ P x ∗ R ⊢ WP (f (f x)) { r => P r ∗ R } := by
  iintro ⟨#Hf, Hx, HR⟩
  wp_apply Hf using [Hx] as y Hy
  wp_apply Hf using [Hy] as r Hr
  iframe

theorem fromStoredData [Noel.Affine Local.Assertion] (R : Local.Assertion)
    (realize : R ⊢ Preserves f P) (x : Val) :
    R ∗ P x ⊢ WP (f (f x)) { y => P y } := by
  iintro ⟨HR, Hx⟩
  icases realize $$ HR with #Hf
  wp_apply Hf using [Hx] as y Hy
  iapply Hf
  iexact Hy

end Noel.Examples
