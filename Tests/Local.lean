import Examples.Twice

open Noel hiding Assertion
open Noel.Carol Iris.BI Iris.Std

/-! Expected-type disambiguation, ordinary Lean syntax and lexical scope. -/
namespace CarolTests
namespace Checks
open Noel.Carol.Local
variable [c : Logic]
def keep (R : Assertion) (f : Expr) : Assertion :=
  R ∗ □ { R } f { R }
example (R : Assertion) (f : Expr) : keep R f =
    iprop(R ∗ □ SPEC[c.stage] { R } f {{ _, R }}) := rfl
def outer (P : Val → Assertion) : Assertion := ∀ x, P x
def choose (P : Val → Assertion) : Assertion := ∃ x, P x
def both (P Q : Assertion) : Assertion := P ∧ Q
def either (P Q : Assertion) : Assertion := P ∨ Q
def assume (P Q : Assertion) : Assertion := P → Q
def fact (n : Nat) : Assertion := ⌜n = 1 ∧ n ≤ 2⌝
def closed : Assertion := emp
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
example (P Q : Client) : both P Q = iprop(P ∧ Q) := rfl
example (P : Val → Client) : allClients P = iprop(∀ x, P x) := rfl
example (P : Val → Client) : ex P = iprop(∃ x, P x) := rfl
example (P Q : Client) : mayUse P Q = iprop(P → Q) := rfl
example (P Q : Client) : either P Q = iprop(P ∨ Q) := rfl
end Aliases

namespace Types
structure Box where
  item : Nat
instance : Singleton Nat Box := ⟨fun n => ⟨n⟩⟩
def baseline (k : Box → Nat → Box → Nat) : Nat := k {1} 2 {3}
section
open Noel.Carol.Local
def plain (k : Box → Nat → Box → Nat) : Nat := k {1} 2 {3}
def box (n : Nat) : Box := { n }
def result : Prop := ∀ x : Nat, x > 3 → (x = 4 ∨ x > 4)
def pureForall {α : Type} (p : α → Prop) := ∀ x, p x
def prod (a b : Prop) := a ∧ b
example (p q : Prop) : prod p q = And p q := rfl
def imp : Nat → Nat := fun n => n+1
def usePairs : List (Nat × Nat) := [(0,3),(4,1)]
variable [c : Logic]
def opaqueForall (p : Val → Assertion) : Assertion := ∀ x, p x
example (p : Val → Assertion) : opaqueForall p = iprop(∀ x, p x) := rfl
example (p q : Prop) : (p ∧ q) → (q ∧ p) := fun ⟨hp,hq⟩ => ⟨hq,hp⟩
def hybrid (x : Nat) (P : Assertion) : Assertion := ⌜x = 0 ∨ x = 1⌝ ∗ P
def anon (x : Nat) : Assertion := if x = 0 then emp else ⌜x > 0⌝
end
def after (k : Box → Nat → Box → Nat) : Nat := k {1} 2 {3}
example : baseline = plain := rfl
example : baseline = after := rfl
end Types

open Noel.Carol.Local
section
variable [c : Logic] (P R : Assertion) (Q : Val → Assertion) (e : Expr) (E F : CoPset)

example : ({ P } e @ E { v => Q v }) = (P -∗ WP e @ E { v => Q v }) := rfl
example : (TOTAL { P } e @ E { v => Q v }) = (P -∗ TWP e @ E { v => Q v }) := rfl
example : ({ P } e { v => Q v }) = ({ P } e @ ⊤ { v => Q v }) := rfl
example : ({ P } e @ E { v => Q v }) = SPEC[c.stage,E] { P } e {{ v, Q v }} := rfl
example : ({ P } e { R }) = SPEC[c.stage] { P } e {{ _, R }} := rfl
example : (TOTAL { P } e @ E { v => Q v }) = iprop(P -∗ TWP[c.world,E] e {{ Q }}) := rfl
example : (TOTAL { P } e { R }) = iprop(P -∗ TWP[c.world] e {{ _, R }}) := rfl
example : (TOTAL { P } e @ E { R }) = (P -∗ TWP e @ E { R }) := rfl
example : (WP e @ E { R }) = c.stage.run E e (fun _ => R) := rfl
example : (TWP e @ E { R }) = twp c.world E e (fun _ => R) := rfl

/- The arguments have types from the original environment. The nearest
letI must nevertheless select the new stage, including inside a result. -/
example (σ : Canon.Stage c.world) :
    letI := ofStage σ
    ({ P } e @ E { □ { P } e { R } }) =
      iprop(P -∗ σ.run E e (fun _ => iprop(□ SPEC[σ] { P } e {{ _, R }}))) := rfl

example (σ : Canon.Stage c.world) :
    letI := ofStage σ
    (TOTAL { P } e @ E { R }) = iprop(P -∗ twp c.world E e (fun _ => R)) := rfl

/-- A typed use of an ordinary Lean definition gets the inner instance. -/
example (t : Canon.Stage c.world) (f : Val → Expr) (P : Val → Assertion) :
    (letI := ofStage t; (Examples.Preserves f P : Assertion)) =
      iprop(□ ∀ x, SPEC[t] { P x } (f x) {{ y, P y }}) := by
  fail_if_success
    have _ : (letI := ofStage t; (Examples.Preserves f P : Assertion)) =
        Examples.Preserves f P := rfl
  rfl

example [Noel.Affine Assertion] :
    ({ P } e @ F { R }) ∗ (TOTAL { P } e @ F { R }) ∗ P ⊢ TWP e @ F { R } := by
  iintro ⟨Hsafe, Htotal, HP⟩
  fail_if_success wp_apply Hsafe using [HP] as y Hy
  wp_apply Htotal using [HP] as y Hy
  iexact Hy

example [Noel.Affine Assertion] :
    (TOTAL { P } e @ E { R }) ∗ (TOTAL { P } e @ F { R }) ∗ P ⊢ TWP e @ F { R } := by
  iintro ⟨Hwrong, Hright, HP⟩
  fail_if_success wp_apply Hwrong using [HP] as y Hy
  wp_apply Hright using [HP] as y Hy
  iexact Hy
end

section
variable {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
/-- Both worlds share a language and carrier. Switching is lexical. -/
example (w₁ w₂ : World L A) (e : L.Expr) (R : A) :
    letI := ofWorld w₁
    let first := { R } e { R }
    let other := (letI := ofWorld w₂; { R } e { R })
    first = SPEC[w₁] { R } e {{ _, R }} ∧
      other = SPEC[w₂] { R } e {{ _, R }} ∧
      first = { R } e { R } := by
  exact ⟨rfl,rfl,rfl⟩

end
end CarolTests
