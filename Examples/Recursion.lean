import Examples.Cell
import Noel.Carol.Recursion

/-! Non-tail recursion with an arbitrary spatial precondition. -/
namespace Noel.Cell
open Iris.BI Iris.Std Noel.Carol
open scoped Noel.Carol.Local

def increment (v : Nat) : Expr := .ret (v + 1)

def countdown (f : Nat) : Nat → Expr
  | 0 => .ret 0
  | n + 1 => .seq (.call f n) increment

variable {ρ : Code} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World (lang ρ) A) (f : Nat) (R : A)

/-- The induction hypothesis is the ordinary callback contract under
the same binder as the body. Every call still requires R. -/
theorem nonTailBody : uniform w => ∀ i : Nat,
    (□ ∀ n, { R } (f n) { v => ⌜v = n⌝ ∧ R }) ∗ R ⊢
      WP (countdown f i) { v => ⌜v = i⌝ ∧ R } := by
  wp_library
  intro i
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
    unfold increment
    wp_ret
    isplit
    · ipureintro
      rfl
    iexact HR

/-- Discharge the physical entry steps using the linked code table. -/
theorem nonTail (code : ∀ i, ρ f i = some (countdown f i)) (n : Nat) :
    letI := Local.ofWorld w
    R ⊢ WP (f n) { v => ⌜v = n⌝ ∧ R } :=
  letI := Local.ofWorld w
  recursive_spec w ⊤ (Expr.call f) (countdown f) (fun _ => R)
    (fun i v => ⌜v = i⌝ ∧ R) (fun i => entry (code i)) (nonTailBody w f R) n

end Noel.Cell
