import Examples.Cell
open Noel hiding Assertion
open Noel.Carol Noel.Carol.Local Iris.BI Iris.Std
/-! Regressions for Carol's program positions and evaluation-context search. -/
open Lean Elab Tactic in
local elab "show_goal" : tactic => withMainContext do
  logInfo (← getMainTarget)

namespace CarolTests.Focus
section
variable [c : Logic] [c.lang.HasSeq] (f g h : Val → Expr) (x : Val) (P : Val → Assertion)
variable (R : Assertion) (E F : CoPset)
example : (WP (h (g (f x))) @ E { r => P r }) =
    WP (seq (seq (f x) g) h) @ E { r => P r } := rfl

example : (TOTAL { P x } (g (f x)) @ E { r => P r }) =
    (P x -∗ TWP (seq (f x) g) @ E { r => P r }) := rfl

/- Each call has a different name. The outer two cannot run before f. -/
/--
info:
∗Hg : ∀ y, { P y } (g y) @ E { z => P z }
∗Hh : ∀ z, { P z } (h z) @ E { r => P r }
∗HR : R
∗Hy : P y
⊢ WP (h (g y)) @ E { r => P r ∗ R }
---
info:
∗Hh : ∀ z, { P z } (h z) @ E { r => P r }
∗HR : R
∗Hz : P z
⊢ WP (h z) @ E { r => P r ∗ R }
-/
#guard_msgs in
example :
    ({ P x } (f x) @ E { y => P y }) ∗
    (∀ y, { P y } (g y) @ E { z => P z }) ∗
    (∀ z, { P z } (h z) @ E { r => P r }) ∗ P x ∗ R ⊢
      WP (h (g (f x))) @ E { r => P r ∗ R } := by
  iintro ⟨Hf, Hg, Hh, Hx, HR⟩
  fail_if_success wp_apply Hg using [Hx] as a Ha
  fail_if_success wp_apply Hh using [Hx] as a Ha
  wp_apply Hf using [Hx] as y Hy
  show_goal
  wp_apply Hg using [Hy] as z Hz
  show_goal
  wp_apply Hh using [Hz] as r Hr
  iframe

/- If the innermost position fails, try the enclosing computation. -/
example :
    ({ P x } (g (f x)) { y => P y }) ∗
    (∀ y, { P y } (h y) { r => P r }) ∗ P x ⊢
      WP (h (g (f x))) { r => P r } := by
  iintro ⟨Hgf, Hh, Hx⟩
  wp_apply Hgf using [Hx] as y Hy
  wp_apply Hh using [Hy] as r Hr
  iexact Hr

/- No context for K is installed globally. A local certificate suffices. -/
example (K : Expr → Expr) (hk : c.lang.IsCtx K) :
    ({ P x } (f x) { y => P y }) ∗ P x ∗
    (∀ v, P v -∗ WP (K (c.lang.ofVal v)) { r => P r }) ⊢ WP (K (f x)) { r => P r } := by
  iintro ⟨Hf, Hx, Hk⟩
  fail_if_success wp_apply Hf using [Hx] as y Hy
  letI := Language.EvalFrame.direct hk (f x)
  wp_apply Hf using [Hx] as y Hy
  iapply Hk
  iexact Hy

/--
info:
∗Hmode : { P x } (f x) @ E { y => P y }
∗Hmask : TOTAL { P x } (f x) @ F { y => P y }
□Hf : ∀ y, TOTAL { P y } (f y) @ E { r => P r }
∗Hy : P y
⊢ TWP (f (f y)) @ E { r => P r }
-/
#guard_msgs in
example [Noel.Affine Assertion] :
    ({ P x } (f x) @ E { y => P y }) ∗
    (TOTAL { P x } (f x) @ F { y => P y }) ∗
    (□ ∀ y, TOTAL { P y } (f y) @ E { r => P r }) ∗ P x ⊢
      TWP (f (f (f x))) @ E { r => P r } := by
  iintro ⟨Hmode, Hmask, #Hf, Hx⟩
  fail_if_success wp_apply Hmode using [Hx] as a Ha
  fail_if_success wp_apply Hmask using [Hx] as a Ha
  wp_apply Hf using [Hx] as y Hy
  show_goal
  wp_apply Hf using [Hy] as z Hz
  wp_apply Hf using [Hz] as r Hr
  iexact Hr
end

section
open Noel.Cell
variable {ρ : Code} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World (lang ρ) A) (f g h x : Nat) (P : Nat → A)

/- The exact machine program used in Tests.Execution.twiceTrace. -/
example : letI := ofWorld w
    program(f (f x)) = Expr.seq (.call f x) (.call f) := rfl

example : letI := ofWorld w
    (WP (h (g (f x))) { z => P z }) =
      WP (Expr.seq (.seq (.call f x) (.call g)) (.call h)) { z => P z } := rfl

example : letI := ofWorld w
    (WP (f (Nat.succ x)) { z => P z }) =
      WP (Expr.call f (Nat.succ x)) { z => P z } := rfl

example : letI := ofWorld w
    program(f Expr.load) = Expr.seq .load (.call f) := by
  letI := ofWorld w
  fail_if_success have _ := f x
  rfl

/- A registered address call and an ordinary Lean function can be mixed. -/
example : letI := ofWorld w
    (WP (Expr.store (g x)) { z => P z }) =
      WP (Expr.seq (.call g x) .store) { z => P z } := rfl

example : letI := ofWorld w
    (□ ∀ z, { P z } (f z) { y => P y }) ∗ P x ⊢ WP (f (f (f x))) { z => P z } := by
  letI := ofWorld w
  iintro ⟨#Hf,Hx⟩
  wp_apply Hf using [Hx] as v Hv
  wp_apply Hf using [Hv] as y Hy
  wp_apply Hf using [Hy] as z Hz
  iexact Hz

/- A child and an alternative are subterms, but neither is an evaluation
position in the parent. Failure leaves the original proof state intact. -/
example [Noel.Affine A] : letI := ofWorld w
    WP (f x) { z => P z } ∗ WP (Expr.fork (.call f x)) { z => P z } ⊢
      WP (Expr.fork (.call f x)) { z => P z } := by
  letI := ofWorld w
  iintro ⟨Hchild, H⟩
  fail_if_success wp_apply Hchild using [] as v Hv
  iexact H

example [Noel.Affine A] : letI := ofWorld w
    WP (f x) { z => P z } ∗ WP (Expr.choose (.call f x) .load) { z => P z } ⊢
      WP (Expr.choose (.call f x) .load) { z => P z } := by
  letI := ofWorld w
  iintro ⟨Hleft, H⟩
  fail_if_success wp_apply Hleft using [] as v Hv
  iexact H
end
end CarolTests.Focus
