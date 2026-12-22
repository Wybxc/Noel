import Noel.Vault.Update
import Noel.Carol.Notation

/-! Design probe for a represented saved predicate. Keep the payload type
and the choice of representation out of a client's term. The existing saved
token supplies agreement only. Its concrete laws are in Vault.Resource. -/
namespace Noel.Tests.Indirection
open Iris.BI Iris.Std Noel.Carol

variable {U A : Type} [Noel.BI A] [Persistence A] (V : Vault U A)

/-- The provider chooses the code of each entry once. -/
abbrev savedPred (name : Nat) (P : Nat → A) [r : ∀ n, V.Rep (P n)] : A :=
  V.saved name (fun n => (r n).code)

/-- Ordinary assertion syntax, with no mention of codes or their interpreter. -/
@[instance_reducible] def savedContract (N : Namespace) (tag : Nat) (a : Nat → U) :
    V.Rep (V.inv N (savedPred V tag (fun n => iprop(⌜n = tag⌝ ∗ V.own (a n))))) :=
  inferInstance

/-- Changing the input reuses the selected representation and preserves the name. -/
theorem subst {Γ Δ : Type} (f : Δ → Γ) (name : Γ → Nat)
    (P : Fiber.Pred (Γ × Nat) A) [r : ∀ x n, V.Rep (P (x,n))] :
    Fiber.pull f (fun x => savedPred V (name x) (fun n => P (x,n)) (r := r x)) =
      fun y => savedPred V (name (f y))
        (fun n => Fiber.pull (Fiber.extend f) P (y,n)) (r := r (f y)) := rfl

open scoped Noel.Logic in
/-- Rewriting a saved family by BI equivalence keeps the original token. -/
theorem rewriteSaved (name : Nat) (P Q : Nat → A) [r : ∀ n, V.Rep (P n)]
    (h : ∀ n, P n ⊣⊢ₙ Q n) :
    savedPred V name P =
      savedPred V name Q (r := fun n => (r n).transport (Noel.BI.equiv_iff.mpr (h n))) := rfl

open scoped Carol.Local in
example {L : Language} [MaskedUpdate A] (w : World L A) (e : Nat → L.Expr)
    (Φ : L.Val → A) :
    letI := Local.ofWorld w
    (∀ n, V.Rep (WP (e n) { v => Φ v })) → A := by
  letI := Local.ofWorld w
  let P : Nat → A := fun n => WP (e n) { v => Φ v }
  fail_if_success have _ : ∀ n, V.Rep (P n) := inferInstance
  intro r
  exact savedPred V 0 P (r := r)

end Noel.Tests.Indirection
