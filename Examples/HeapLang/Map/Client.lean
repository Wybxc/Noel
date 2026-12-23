import Examples.HeapLang.Map.Interface

/-! A call through an actual closure is the progress step. The recursive
verification has no access to an implementation of the traversal. -/
namespace Noel.HeapLang.Copy
open Jingle.BI Jingle.Std Noel.Carol Noel.Traversal
open scoped Noel.Carol.Local

def body (m : MapOp) (self : Val) (x : Val) : Expr :=
  match x with
  | .node xs => m (.call self) xs
  | _ => .ret x

variable {m : MapOp} {ρ : Code} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World (lang ρ) A) (R : A)

theorem checkBody [LogicFor w] (map_spec : MapSpec m w) (self x : Val) :
    Callback (Expr.call self) id R ∗ R ⊢ WP (body m self x) { y => ⌜y = x⌝ ∗ R } := by
  cases x
  case node xs =>
    have call := map_spec (Expr.call self) id R xs
    rw [List.map_id] at call
    exact call
  all_goals
    unfold body
    iintro ⟨_, HR⟩
    wp_ret
    iframe
    ipureintro
    rfl

theorem copy (map_spec : MapSpec m w) {tag : Nat} {env : Val}
    (code : ∀ x, ρ tag env x = some (body m (.closure tag env) x)) (t : Val) :
    closed w => R ⊢ WP (Expr.call (.closure tag env) t) { y => ⌜y = t⌝ ∗ R } :=
  recursive_spec w ⊤ (Expr.call (.closure tag env)) (body m (.closure tag env)) (fun _ => R)
    (fun x y => ⌜y = x⌝ ∗ R) (fun j => entry (code j))
    (fun [_] => checkBody w R map_spec (.closure tag env)) t

end Noel.HeapLang.Copy
