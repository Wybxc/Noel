import Noel.Carol.Recursion

/-! The one higher-order callback predicate used by both tree machines. -/
namespace Noel.Traversal
open Jingle.BI Noel.Carol
open scoped Noel.Carol.Local

/-- The callback is reusable. Its input R remains linear. -/
abbrev Callback [c : Local.Logic] (f : Local.Val → Local.Expr)
    (g : Local.Val → Local.Val) (R : Local.Assertion) : Local.Assertion :=
  □ ∀ x, { R } (f x) { y => ⌜y = g x⌝ ∗ R }

end Noel.Traversal
