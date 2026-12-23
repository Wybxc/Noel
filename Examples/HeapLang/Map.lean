import Examples.HeapLang.Map.Client
import Examples.HeapLang.Map.Provider
import Noel.HeapLang

/-! A recursive copy can carry any linear resource through the traversal.
The provider has no knowledge of the closure's code label. -/
namespace Noel.HeapLang.Copy
open Jingle.BI Jingle.Std Carol
open scoped Carol.Local

def implementation (tag : Nat) (env x : Val) : Expr :=
  body traverse (.closure tag env) x

variable [m : Model] [p : Program]

theorem spec {tag : Nat} (code : ∀ x, p.code tag .unit x = some (implementation tag .unit x))
    (R : PropH) (t : Val) :
    closed (world p.code) => R ⊢ WP (Expr.call (.closure tag .unit) t) { r => ⌜r = t⌝ ∗ R } :=
  copy (world p.code) R (traverse_spec _) code t

theorem run {tag : Nat} (code : ∀ x, p.code tag .unit x = some (implementation tag .unit x))
    (t : Val) :
    closed (world p.code) => emp ⊢ WP (Expr.call (.closure tag .unit) t) { r => ⌜r = t⌝ } := by
  wp_closed
  iintro _
  wp_apply (spec code emp t) using [] as r ⟨%hr,_⟩
  ipureintro
  exact hr

end Noel.HeapLang.Copy
