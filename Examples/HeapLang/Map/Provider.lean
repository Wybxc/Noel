import Examples.HeapLang.Map.Interface

/-! The library recurses only over the list spine. The recursive result
is always a node, as certified by the postcondition below. -/
namespace Noel.HeapLang.Copy
open Jingle.BI Jingle.Std Noel.Carol Noel.Traversal
open scoped Noel.Carol.Local

private def children : Val → List Val
  | .node xs => xs
  | _ => []

def traverse (f : Val → Expr) : List Val → Expr
  | [] => .ret (.node [])
  | x :: xs => .seq (f x) fun y =>
      .seq (traverse f xs) fun ys => .ret (.node (y :: (children ys)))

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A] [Noel.BIAffine A]

theorem traverse_spec {ρ : Code} (w : World (lang ρ) A) : MapSpec traverse w := by
  intro _ f g R xs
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

end Noel.HeapLang.Copy
