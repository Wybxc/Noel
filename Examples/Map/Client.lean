import Examples.Map.Interface

/-! No import of the provider. In particular there is no equation for m
available when we check the recursive client. -/
namespace Noel.Traversal
open Iris.BI Iris.Std Noel.Carol Noel.Canon
open scoped Noel.Carol.Local

variable {m : MapOp} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World (lang m) A) (R : A)

section
variable (map_spec : MapSpec m w)
include map_spec

theorem copyBody :
    library w => ∀ (t : Tree),
      Callback Expr.copy id R ∗ R ⊢ WP (m Expr.copy t.children) { y => ⌜y = t⌝ ∗ R } := by
  wp_library
  intro t
  cases t with
  | node xs =>
    have call := map_spec Expr.copy id R xs
    rw [List.map_id] at call
    exact call
end

/-- The external result contains no code equation or pending assumption. -/
theorem copy (map_spec : MapSpec m w) (t : Tree) :
    closed w => R ⊢ WP (Expr.copy t) { y => ⌜y = t⌝ ∗ R } :=
  recursive_spec w ⊤ Expr.copy (fun x => m .copy x.children) (fun _ => R)
    (fun x y => ⌜y = x⌝ ∗ R) (entry m) (copyBody w R map_spec) t

end Noel.Traversal
