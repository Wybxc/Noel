import Examples.Map.Interface

/-! The only structural recursion in the library is on the list spine. -/
namespace Noel.Traversal
open Iris.BI Iris.Std Noel.Carol Noel.Canon
open scoped Noel.Carol.Local

def traverse (f : Tree → Expr) : List Tree → Expr
  | [] => .ret (.node [])
  | x :: xs => .seq (f x) fun y =>
      .seq (traverse f xs) fun ys => .ret (.node (y :: ys.children))

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A] [Noel.Affine A]

theorem traverse_spec (w : World (lang traverse) A) : MapSpec traverse w := by
  intro σ f g R xs
  letI := Local.ofStage σ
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

end Noel.Traversal
