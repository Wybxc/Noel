import Noel.Carol.Tactics

/-! The callback is unknown. Callers need no registry or code representation. -/
namespace Noel.Examples
open Iris.BI Iris.Std Noel.Carol
variable {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World L A) (f : L.Val → L.Expr) (P : L.Val → A)

abbrev Maps : A := iprop(□ ∀ x, SPEC[w] { P x } (f x) {{ y, P y }})

variable [L.HasSeq]

/-- This variant exposes the exact premise without using the unfinished rules. -/
theorem twiceUnder
    (cut : ∀ {e : L.Expr} {k : L.Val → L.Expr} {p q : L.Val → A},
      WP[w] e {{ p }} ∗ (∀ v, p v -∗ WP[w] (k v) {{ q }}) ⊢ WP[w] (w.seq e k) {{ q }})
    (x : L.Val) :
    Maps w f P ∗ P x ⊢ WP[w] (w.seq (f x) f) {{ y, P y }} := by
  iintro ⟨#Hf, Hx⟩
  iapply cut
  isplitl [Hx]
  · iapply Hf
    iexact Hx
  · iintro %y Hy
    iapply Hf
    iexact Hy

/-- Final client interface. Depends on the gaps behind wp_seq_cut. -/
theorem twice (x : L.Val) :
    Maps w f P ∗ P x ⊢ WP[w] (w.seq (f x) f) {{ y, P y }} := by
  iintro ⟨#Hf, Hx⟩
  wp_apply Hf using [Hx] as y Hy
  iapply Hf
  iexact Hy

/-- The same two calls preserve an arbitrary spatial frame. -/
theorem twice_frame (x : L.Val) (R : A) :
    Maps w f P ∗ P x ∗ R ⊢ WP[w] (w.seq (f x) f) {{ r, P r ∗ R }} := by
  iintro ⟨#Hf, Hx, HR⟩
  wp_apply Hf using [Hx] as y Hy
  wp_apply Hf using [Hy] as r Hr
  iframe

theorem fromStoredData [Noel.Affine A] (R : A) (realize : R ⊢ Maps w f P) (x : L.Val) :
    R ∗ P x ⊢ WP[w] (w.seq (f x) f) {{ y, P y }} := by
  iintro ⟨HR, Hx⟩
  icases realize $$ HR with #Hf
  wp_apply Hf using [Hx] as y Hy
  iapply Hf
  iexact Hy

end Noel.Examples
