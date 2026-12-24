import Noel.HeapLang.Notation
import Noel.Carol.Atomic

/-! Client-facing operations. A fresh cell initializes an abstract object.
Its representation is private to the provider after that step. -/
namespace Noel.HeapLang
open Jingle.BI Jingle.Std Carol
open scoped Carol.Local

def popped : List Val → Val
  | [] => .unit
  | v :: _ => .node [v]

variable [m : Model]

structure Counter (ρ : Code) where
  inc : Val → Expr
  value : Val → Nat → PropH
  init : ∀ a, a ↦ 0 ⊢ value a 0
  [store : ∀ a n, Storable (value a n)]
  increment : ∀ a D, closed (world ρ) =>
    ⊢ ATOMIC ⟨ n => value a n ⟩ (inc a) @ D ⟨ value a (n+1) | .nat (n+1) ⟩

structure Stack (ρ : Code) where
  push : Val → Val → Expr
  pop : Val → Expr
  contents : Val → List Val → PropH
  init : ∀ a, a ↦ Val.node [] ⊢ contents a []
  [store : ∀ a xs, Storable (contents a xs)]
  push_spec : ∀ a v D, closed (world ρ) =>
    ⊢ ATOMIC ⟨ xs => contents a xs ⟩ (push a v) @ D ⟨ contents a (v :: xs) | .unit ⟩
  pop_spec : ∀ a D, closed (world ρ) =>
    ⊢ ATOMIC ⟨ xs => contents a xs ⟩ (pop a) @ D ⟨ contents a xs.tail | popped xs ⟩

end Noel.HeapLang
