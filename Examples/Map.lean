import Examples.Map.Provider
import Examples.Map.Client

namespace Noel.Traversal
open Iris.BI Iris.Std Noel.Carol Noel.Canon
variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A] [Noel.Affine A]
variable (w : World (lang traverse) A) (R : A)

theorem linked (t : Tree) :
    R ⊢ WP[w] (Expr.copy t) {{ y, ⌜y = t⌝ ∗ R }} :=
  copy w R (traverse_spec w) t

/-- Ordinary clients see the original WP on both sides. -/
theorem ordinary (f : Tree → Expr) (g : Tree → Tree) (xs : List Tree) :
    (□ ∀ x, SPEC[w] { R } (f x) {{ y, ⌜y = g x⌝ ∗ R }}) ∗ R ⊢
      WP[w] (traverse f xs) {{ t, ⌜t = Tree.node (xs.map g)⌝ ∗ R }} :=
  traverse_spec w .closed f g R xs

end Noel.Traversal
