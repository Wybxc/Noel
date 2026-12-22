import Examples.Twice
/-! Compare the actual proof-mode printer before and after a call.
A leftover Hspec or a raw semantic application must fail the build. -/
open Noel hiding Assertion
open Noel.Carol Iris.BI Iris.Std
open Noel.Carol.Local

open Lean Elab Tactic in
local elab "show_goal" : tactic => withMainContext do
  logInfo (← getMainTarget)

namespace CarolTests
variable [c : Logic] [c.lang.HasSeq] (P : Val → Assertion) (x : Val)
    (E F : CoPset) (f : Val → Expr) (R : Assertion) (e : Expr)

/- The framed client in the README, including both continuations. -/
/--
info:
□Hf : ∀ x, { P x } (f x) { y => P y }
∗Hx : P x
∗HR : R
⊢ WP (f (f x)) { r => P r ∗ R }
---
info:
□Hf : ∀ x, { P x } (f x) { y => P y }
∗HR : R
∗Hy : P y
⊢ WP (f y) { r => P r ∗ R }
---
info:
□Hf : ∀ x, { P x } (f x) { y => P y }
∗HR : R
∗Hr : P r
⊢ P r ∗ R
-/
#guard_msgs in
example : Examples.Preserves f P ∗ P x ∗ R ⊢ WP (f (f x)) { r => P r ∗ R } := by
  iintro ⟨#Hf, Hx, HR⟩
  show_goal
  wp_apply Hf using [Hx] as y Hy
  show_goal
  wp_apply Hf using [Hy] as r Hr
  show_goal
  iframe

/--
info:
□Hf : ∀ x, { P x } (f x) { y => P y }
∗Hx : P x
⊢ WP (f (f x)) { y => P y }
---
info:
□Hf : ∀ x, { P x } (f x) { y => P y }
∗Hy : P y
⊢ WP (f y) { y => P y }
-/
#guard_msgs in
example : (□ ∀ x, { P x } (f x) { y => P y }) ∗ P x ⊢ WP (f (f x)) { y => P y } := by
  iintro ⟨#Hf, Hx⟩
  show_goal
  wp_apply Hf using [Hx] as y Hy
  show_goal
  iapply Hf
  iexact Hy

/--
info:
□Hf : ∀ x, TOTAL { P x } (f x) @ E { y => P y }
∗Hx : P x
⊢ TWP (f (f x)) @ E { y => P y }
---
info:
□Hf : ∀ x, TOTAL { P x } (f x) @ E { y => P y }
∗Hy : P y
⊢ TWP (f y) @ E { y => P y }
-/
#guard_msgs in
example : (□ ∀ x, TOTAL { P x } (f x) @ E { y => P y }) ∗ P x ⊢
    TWP (f (f x)) @ E { y => P y } := by
  iintro ⟨#Hf, Hx⟩
  show_goal
  wp_apply Hf using [Hx] as y Hy
  show_goal
  wp_apply Hf using [Hy] as z Hz
  iexact Hz

/--
info:
∗H : { P } e @ E { v => Q v }
∗HP : P
⊢ WP e @ E { v => Q v }
---
info:
∗Hv : Q v
⊢ Q v
-/
#guard_msgs in
example (P : Assertion) (Q : Val → Assertion) :
    ({ P } e @ E { v => Q v }) ∗ P ⊢ WP e @ E { v => Q v } := by
  iintro ⟨H, HP⟩
  show_goal
  wp_apply H using [HP] as v Hv
  show_goal
  iexact Hv

/--
info:
∗H : { R } e @ (E ∪ F) { R }
∗HR : R
⊢ WP e @ (E ∪ F) { R }
-/
#guard_msgs in
example : ({ R } e @ (E ∪ F) { R }) ∗ R ⊢ WP e @ (E ∪ F) { R } := by
  iintro ⟨H, HR⟩
  show_goal
  wp_apply H using [HR] as r Hr
  iexact Hr

/--
info:
∗H : TOTAL { R } e { R }
∗HR : R
⊢ TWP e { R }
-/
#guard_msgs in
example : (TOTAL { R } e { R }) ∗ R ⊢ TWP e { R } := by
  iintro ⟨H, HR⟩
  show_goal
  wp_apply H using [HR] as r Hr
  iexact Hr

end CarolTests

namespace CarolTests.Closed
variable {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
  (w : World L A) (E : CoPset) (e : L.Expr) (Q : L.Val → A)

/--
info:
∗H : WP e @ E { v => Q v }
⊢ WP e @ E { v => Q v }
-/
#guard_msgs in
example :
    letI := ofWorld w
    wp w E e Q ⊢ WP e @ E { v => Q v } := by
  letI := ofWorld w
  iintro H
  show_goal
  iexact H
end CarolTests.Closed

namespace CarolTests.Nested
variable [c : Logic] (σ : Canon.Stage c.world) (e : Expr) (P : Assertion)
/--
info:
∗H :
letI := ofWorld Logic.world;
{ P } e { P }
∗HP : P
⊢ WP e { P }
-/
#guard_msgs in
example :
    letI := ofStage σ
    (letI := ofWorld c.world; { P } e { P }) ∗ P ⊢ WP e { P } := by
  letI := ofStage σ
  iintro ⟨H,HP⟩
  show_goal
  wp_apply H using [HP] as v Hr
  iexact Hr

/--
info:
∗H : { P } make { k => □ { P } (use k) { P } }
∗HP : P
⊢ WP make { k => □ { P } (use k) { P } }
---
info:
□Hcall : { P } (use k) { P }
⊢ □ { P } (use k) { P }
-/
#guard_msgs in
example (make : Expr) (use : Val → Expr) :
    ({ P } make { k => □ { P } (use k) { P } }) ∗ P ⊢
      WP make { k => □ { P } (use k) { P } } := by
  iintro ⟨H,HP⟩
  show_goal
  wp_apply H using [HP] as k #Hcall
  show_goal
  iframe #
end CarolTests.Nested
