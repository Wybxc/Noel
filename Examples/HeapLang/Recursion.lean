import Noel.HeapLang.Notation
import Noel.Carol.Recursion

/-! Non-tail recursion with an arbitrary spatial precondition. -/
namespace Noel.HeapLang.Recursion
open Jingle.BI Jingle.Std Noel.Carol
open scoped Noel.Carol.Local

def increment : Val → Expr
  | .nat v => .ret (.nat (v + 1))
  | v => .ret v

def countdown (f : Val) : Nat → Expr
  | 0 => .ret 0
  | n + 1 => .seq (.call f (.nat n)) increment

variable {ρ : Code} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World (lang ρ) A) {tag : Nat} {env : Val} (R : A)

/-- The induction hypothesis is the ordinary callback contract under
the same binder as the body. Every call still requires R. -/
theorem nonTailBody [LogicFor w] (f : Val) (i : Nat) :
    (□ ∀ n : Nat, { R } (f (Val.nat n)) { v => ⌜v = Val.nat n⌝ ∧ R }) ∗ R ⊢
      WP (countdown f i) { v => ⌜v = Val.nat i⌝ ∧ R } := by
  iintro ⟨#IH,HR⟩
  cases i with
  | zero =>
    rw [countdown]
    wp_ret
    isplit
    · ipureintro
      rfl
    iexact HR
  | succ n =>
    rw [countdown]
    wp_apply IH using [HR] as v ⟨%hv,HR⟩
    subst v
    rw [increment]
    wp_ret
    isplit
    · ipureintro
      rfl
    iexact HR

/-- Discharge the physical entry steps using the linked code table. -/
theorem nonTail (code : ∀ i, ρ tag env (.nat i) = some (countdown (.closure tag env) i)) (n : Nat) :
    closed w => R ⊢ WP (Expr.call (.closure tag env) (.nat n)) { v => ⌜v = Val.nat n⌝ ∧ R } :=
  recursive_spec w ⊤ (fun i => Expr.call (.closure tag env) (.nat i))
    (countdown (.closure tag env)) (fun _ => R)
    (fun i v => ⌜v = Val.nat i⌝ ∧ R) (fun i => entry (code i))
    (nonTailBody w R (.closure tag env)) n

end Noel.HeapLang.Recursion
