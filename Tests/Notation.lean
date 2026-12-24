import Examples.Twice

open Noel
open Noel.Carol Jingle.Std

/-! Expected-type disambiguation, ordinary Lean syntax and lexical scope. -/
namespace CarolTests
section Resources
open scoped Carol.Local
variable {A : Type} [Noel.BI A] [Persistence A]
/-- Defining assertion families does not require a program or a world. -/
def both (P Q : A) : A := P ∧ Q
def family (P : Nat → A) : A := ∀ i, P i ∨ P (i + 1)
def transform (P Q : A) : A := P → Q
example (P : Nat → A) (i : Nat) : family P ⊢ P i ∨ P (i + 1) := by
  iintro H
  iunfold family at H
  iapply H

/- A plain BI continues to support assertion notation. The adapter
cannot infer a missing law just by projecting it from itself. -/
variable [BasicUpdate A] [MaskedUpdate A] [Jingle.BIUpdateFUpdate A] [Jingle.BI.BIPersistentlyExist A]

example [Noel.BIAffine A] (P : A) : P ⊢ P := by
  fail_if_success have _ : Jingle.BI.BIPersistentlyForall A := inferInstance
  fail_if_success have _ : AssertionLogic A := inferInstance
  exact BI.entails_refl

example [Jingle.BI.BIPersistentlyForall A] (P : A) : P ⊢ P := by
  fail_if_success have _ : Noel.BIAffine A := inferInstance
  fail_if_success have _ : AssertionLogic A := inferInstance
  exact BI.entails_refl
end Resources

namespace Checks
open Noel.Carol.Local
variable [c : Logic]
def keep (R : Assertion) (f : Expr) : Assertion :=
  R ∗ { R } f { R }
def outer (P : Val → Assertion) : Assertion := ∀ x, P x
def choose (P : Val → Assertion) : Assertion := ∃ x, P x
def both (P Q : Assertion) : Assertion := P ∧ Q
def either (P Q : Assertion) : Assertion := P ∨ Q
def assume (P Q : Assertion) : Assertion := P → Q
def fact (n : Nat) : Assertion := ⌜n = 1 ∧ n ≤ 2⌝
def emptyResource : Assertion := emp
def standard : Prop := ∀ n : Nat, ∃ m, m = n ∧ m ≥ n
def leanEither (P Q : Prop) : Prop := P ∨ Q
def leanAll (P : Val → Prop) : Prop := ∀ x, P x
example : standard := fun n => ⟨n,rfl,Nat.le_refl n⟩
def sub := {x : Nat // x > 0}
structure Pair where
  a : Nat
  b : Nat
def field : Pair := { a := 0, b := 1 }
def usePair (q : Pair) := {q with a := 2}
def ordinaryFun (k : Pair → Pair → Nat) : Nat := k { a := 1, b := 3 } { a := 4, b := 6 }
def seqList (x : Nat) : List Nat := [x,x]
end Checks

namespace Aliases
open Noel.Carol.Local
variable [c : Logic]
abbrev Client := Assertion
def both (P Q : Client) : Client := P ∧ Q
def allClients (P : Val → Client) : Client := ∀ x, P x
def ex (P : Val → Client) : Client := ∃ x, P x
def mayUse (P Q : Client) : Client := P → Q
def either (P Q : Client) : Client := P ∨ Q
end Aliases

namespace Types
structure Box where
  item : Nat
instance : Singleton Nat Box := ⟨fun n => ⟨n⟩⟩
section
open Noel.Carol.Local
def plain (k : Box → Nat → Box → Nat) : Nat := k {1} 2 {3}
def box (n : Nat) : Box := { n }
def result : Prop := ∀ x : Nat, x > 3 → (x = 4 ∨ x > 4)
def pureForall {α : Type} (p : α → Prop) := ∀ x, p x
def imp : Nat → Nat := fun n => n+1
def usePairs : List (Nat × Nat) := [(0,3),(4,1)]
variable [c : Logic]
def opaqueForall (p : Val → Assertion) : Assertion := ∀ x, p x
example (p q : Prop) : (p ∧ q) → (q ∧ p) := fun ⟨hp,hq⟩ => ⟨hq,hp⟩
def hybrid (x : Nat) (P : Assertion) : Assertion := ⌜x = 0 ∨ x = 1⌝ ∗ P
def anon (x : Nat) : Assertion := if x = 0 then emp else ⌜x > 0⌝
end
end Types

open Noel.Carol.Local
section
variable [c : Logic] (P R : Assertion) (e : Expr) (E F : CoPset)

example : ({ P } e @ E { R }) = (□ (P -∗ WP e @ E { R })) := rfl
example : (TOTAL { P } e @ E { R }) = (□ (P -∗ TWP e @ E { R })) := rfl

/-- The innermost interpretation is used by a named higher-order contract. -/
example (t : Canon.Hypotheses c.world) (f : Val → Expr) (P : Val → Assertion) (x : Val) :
    letI := ofWorld c.world t
    (Examples.Preserves f P : Assertion) ∗ P x ⊢ WP (f x) { y => P y } := by
  letI := ofWorld c.world t
  iintro ⟨H,Hx⟩
  iapply H
  iexact Hx

example :
    ({ P } e @ F { R }) ∗ (TOTAL { P } e @ F { R }) ∗ P ⊢ TWP e @ F { R } := by
  iintro ⟨Hsafe, Htotal, HP⟩
  fail_if_success wp_apply Hsafe using [HP] as y Hy
  wp_apply Htotal using [HP] as y Hy
  iexact Hy

example :
    (TOTAL { P } e @ E { R }) ∗ (TOTAL { P } e @ F { R }) ∗ P ⊢ TWP e @ F { R } := by
  iintro ⟨Hwrong, Hright, HP⟩
  fail_if_success wp_apply Hwrong using [HP] as y Hy
  wp_apply Hright using [HP] as y Hy
  iexact Hy
end

section
variable {L : Language} {A : Type} [AssertionLogic A]
/-- Both worlds share a language and carrier. Switching is lexical. -/
example (w₁ w₂ : World L A) (e : L.Expr) (R : A) :
    letI := ofWorld w₁ .closed
    (closed w₂ => { R } e { R }) ∗ ({ R } e { R }) ∗ R ⊢ WP e { R } := by
  letI := ofWorld w₁ .closed
  iintro ⟨Hforeign,Hhere,HR⟩
  fail_if_success wp_apply Hforeign using [HR] as x H
  wp_apply Hhere using [HR] as x H
  iexact H

end
end CarolTests
