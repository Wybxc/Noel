import Noel.Vault.Update
import Noel.Carol.Notation

namespace Noel.Tests
open Iris.BI Iris.Std Noel.Carol

variable {U A : Type} [Noel.BI A] [Persistence A] (V : Vault U A)

example (N : Namespace) (x : U) (p : Prop) :
    V.Rep (V.inv N iprop(⌜p⌝ ∗ V.own x)) := inferInstance

example (a : Nat → U) : V.Rep iprop(∃ n, V.own (a n)) := inferInstance

/-- The whole stored specification elaborates directly from the public syntax. -/
@[instance_reducible] def storedContract (N : Namespace) (a : Nat → U) (tag : Nat) (f : Nat → Vault.Formula U) :
    V.Rep (V.inv N iprop(□ ∀ n : Nat,
      (⌜n = tag⌝ ∧ V.saved tag f) -∗ (V.own (a n) ∨ ∃ m, V.own (a m)))) :=
  inferInstance

-- A representation must be supplied at the boundary of an abstract predicate.
example (P : A) : V.Rep P → V.Rep P := by
  fail_if_success have _ : V.Rep P := inferInstance
  exact id

open scoped Carol.Local in
example {L : Language} [MaskedUpdate A] (w : World L A) (e : L.Expr) (Φ : L.Val → A) :
    letI := Local.ofWorld w
    V.Rep (WP e { v => Φ v }) → V.Rep (WP e { v => Φ v }) := by
  letI := Local.ofWorld w
  fail_if_success have _ : V.Rep (WP e { v => Φ v }) := inferInstance
  fail_if_success have _ : V.Rep (TWP e { v => Φ v }) := inferInstance
  let nested : A := ⌜True⌝ ∧ WP e { v => Φ v }
  fail_if_success have _ : V.Rep nested := inferInstance
  exact id

example {R : Type} [RA R] : True := by
  fail_if_success have _ : BILoeb (Assertion R) := inferInstance
  fail_if_success have _ : BILaterContractive (Assertion R) := inferInstance
  trivial

end Noel.Tests
