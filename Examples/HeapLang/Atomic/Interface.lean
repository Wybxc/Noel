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
  increment : ∀ a E F, Atomic.Triple (world ρ) E F (inc a)
    (value a) (fun n (_ : Unit) => value a (n+1)) (fun n _ => .nat (n+1))

structure Stack (ρ : Code) where
  push : Val → Val → Expr
  pop : Val → Expr
  contents : Val → List Val → PropH
  init : ∀ a, a ↦ Val.node [] ⊢ contents a []
  [store : ∀ a xs, Storable (contents a xs)]
  push_spec : ∀ a v E F, Atomic.Triple (world ρ) E F (push a v)
    (contents a) (fun xs (_ : Unit) => contents a (v :: xs)) (fun _ _ => .unit)
  pop_spec : ∀ a E F, Atomic.Triple (world ρ) E F (pop a)
    (contents a) (fun xs (_ : Unit) => contents a xs.tail) (fun xs _ => popped xs)

end Noel.HeapLang
