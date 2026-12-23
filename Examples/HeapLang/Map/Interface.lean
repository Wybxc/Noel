import Examples.Map.Callback
import Noel.HeapLang.Semantics

/-! The provider controls how to iterate over the children. A separate
recursive client sees a contract that is uniform in its caller's logic. -/
namespace Noel.HeapLang.Copy
open Jingle.BI Jingle.Std Noel.Carol Noel.Traversal
open scoped Noel.Carol.Local

abbrev MapOp := (Val → Expr) → List Val → Expr

variable {ρ : Code} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]

abbrev MapSpec (m : MapOp) (w : World (lang ρ) A) : Prop :=
  ∀ [LogicFor w] (f : Val → Expr) (g : Val → Val) (R : A) (xs : List Val),
    Callback f g R ∗ R ⊢ WP (m f xs) { t => ⌜t = Val.node (xs.map g)⌝ ∗ R }

end Noel.HeapLang.Copy
