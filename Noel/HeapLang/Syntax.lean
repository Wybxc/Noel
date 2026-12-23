/-! A call-by-value language in administrative normal form. A closure
is a code label with one captured value, which may itself be a tree of
closures and references. Sequencing binds the result as a Lean variable. -/
namespace Noel.HeapLang

inductive Val where
  | unit
  | nat (n : Nat)
  | loc (l : Nat)
  | closure (tag : Nat) (capture : Val)
  | node (children : List Val)
  deriving Repr, Inhabited

/- Executable structural equality for CAS, including captured values
and finite trees. Lean's deriving handler does not cover nested lists. -/
mutual
  def Val.decEq (v w : Val) : Decidable (v = w) := by
    cases v <;> cases w <;> try (apply isFalse; intro h; cases h; done)
    · exact isTrue rfl
    · rename_i a b
      exact decidable_of_iff (a = b) ⟨congrArg Val.nat, Val.nat.inj⟩
    · rename_i a b
      exact decidable_of_iff (a = b) ⟨congrArg Val.loc, Val.loc.inj⟩
    · rename_i f a g b
      letI := Val.decEq a b
      exact decidable_of_iff (f = g ∧ a = b) ⟨fun ⟨rfl,rfl⟩ => rfl, Val.closure.inj⟩
    · rename_i xs ys
      letI := Val.listDecEq xs ys
      exact decidable_of_iff (xs = ys) ⟨congrArg Val.node, Val.node.inj⟩

  def Val.listDecEq (xs ys : List Val) : Decidable (xs = ys) := by
    cases xs <;> cases ys <;> try (apply isFalse; intro h; cases h; done)
    · exact isTrue rfl
    · rename_i x xs y ys
      letI := Val.decEq x y
      letI := Val.listDecEq xs ys
      exact decidable_of_iff (x = y ∧ xs = ys) ⟨fun ⟨rfl,rfl⟩ => rfl, List.cons.inj⟩
end
instance : DecidableEq Val := Val.decEq

instance (n : Nat) : OfNat Val n := ⟨.nat n⟩

inductive Expr where
  | ret (v : Val)
  | call (f x : Val)
  | alloc (v : Val)
  | load (a : Val)
  | store (a v : Val)
  | free (a : Val)
  | cas (a expected desired : Val)
  | fork (child : Expr)
  | seq (e : Expr) (k : Val → Expr)

/-- A body can call its own label or a closure passed by its caller. -/
abbrev Code := Nat → Val → Val → Option Expr

def Code.empty : Code := fun _ _ _ => none

def Code.bind (ρ : Code) (tag : Nat) (body : Val → Val → Expr) : Code :=
  fun f env x => if f = tag then some (body env x) else ρ f env x

def asVal : Expr → Option Val
  | .ret v => some v
  | _ => none

end Noel.HeapLang
