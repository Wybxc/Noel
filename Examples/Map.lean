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

end Noel.Traversal
