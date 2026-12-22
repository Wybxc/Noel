import Examples.Map.Provider
import Examples.Map.Client

namespace Noel.Traversal
open Iris.BI Iris.Std Noel.Carol Noel.Canon
open scoped Noel.Carol.Local
variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A] [Noel.Affine A]
variable (w : World (lang traverse) A) (R : A)

theorem linked (t : Tree) :
    letI := Local.ofWorld w
    R ⊢ WP (Expr.copy t) { y => ⌜y = t⌝ ∗ R } :=
  copy w R (traverse_spec w) t

/-- Ordinary clients see the original WP on both sides. -/
theorem ordinary (f : Tree → Expr) (g : Tree → Tree) (xs : List Tree) :
    letI := Local.ofWorld w
    Callback f g R ∗ R ⊢ WP (traverse f xs) { t => ⌜t = Tree.node (xs.map g)⌝ ∗ R } := by
  letI := inWorld w
  exact traverse_spec w f g R xs

end Noel.Traversal
