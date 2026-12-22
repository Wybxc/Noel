import Studies.Modularity.Map
import Examples.Map.Provider

/-! A concrete realization. Only this side imports the traversal provider. -/
namespace Noel.Study
open Carol Canon Traversal Iris.BI Iris.Std
open scoped Carol.Local

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]

theorem traversal [Noel.Affine A] (w : World (lang traverse) A) : MapLaw traverse w := by
  wp_library
  intro f g R xs
  induction xs with
  | nil =>
    rw [traverse]
    iintro ⟨_, HR⟩
    wp_ret
    iframe
    ipureintro
    rfl
  | cons x xs ih =>
    rw [traverse]
    iintro ⟨#Hf, HR⟩
    wp_apply Hf using [HR] as y ⟨%hy, HR⟩
    wp_apply ih using [HR] as ys ⟨%hys, HR⟩
    wp_ret
    iframe
    ipureintro
    rw [hy, hys]
    rfl

theorem linked [Noel.Affine A] (w : World (lang traverse) A) (R : A) (t : Tree) :
    letI := Local.ofWorld w
    R ⊢ WP (Expr.copy t) { y => ⌜y = t⌝ ∗ R } :=
  copy w (traversal w) R t


end Noel.Study
