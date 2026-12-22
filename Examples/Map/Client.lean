import Examples.Map.Interface

/-! No import of the provider. In particular there is no equation for m
available when we check the recursive client. -/
namespace Noel.Traversal
open Iris.BI Iris.Std Noel.Carol Noel.Canon

variable {m : MapOp} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World (lang m) A) (R : A)

theorem copyBody (map_spec : MapSpec m w) (σ : Stage w) (t : Tree) :
    Callback σ Expr.copy id R ∗ R ⊢
      WP[σ] (m Expr.copy t.children) {{ y, ⌜y = t⌝ ∗ R }} := by
  cases t with
  | node xs =>
    have call := map_spec σ Expr.copy id R xs
    rw [List.map_id] at call
    exact call

/-- The external result contains no stage, code equation or recursive premise. -/
theorem copy (map_spec : MapSpec m w) (t : Tree) :
    R ⊢ WP[w] (Expr.copy t) {{ y, ⌜y = t⌝ ∗ R }} :=
  recursive w ⊤ Expr.copy (fun x => m .copy x.children) (fun _ => R)
    (fun x y => iprop(⌜y = x⌝ ∗ R)) (entry m) (copyBody w R map_spec) t

end Noel.Traversal
