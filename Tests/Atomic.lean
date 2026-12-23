import Noel.HeapLang

/-! Proof-mode boundaries for updates and atomic access. -/
namespace Noel.Tests.Atomic
open HeapLang Jingle.BI Jingle.Std Carol
open scoped Noel.Carol.Local
variable [m : Model] [p : Program] (N : Namespace) (a n : Val)

open Lean Elab Tactic in
local elab "show_atomic_goal" : tactic => withMainContext do
  logInfo (← getMainTarget)

/- A linear return capability and a reduced mask until the load finishes. -/
/--
info:
□Hi : inv N (a ↦ n)
∗Hw : a ↦ n
∗Hclose : a ↦ n ={⊤ \ ↑N,⊤}=∗ emp
⊢ TWP (Expr.load a) @ (⊤ \ ↑N) { v => |={⊤ \ ↑N,⊤}=> ⌜v = n⌝ }
-/
#guard_msgs in
theorem totalRead :
    closed (world p.code) => inv N (a ↦ n) ⊢ TWP (Expr.load a) { v => ⌜v = n⌝ } := by
  wp_closed
  iintro #Hi
  iinv Hi with Hw Hclose
  show_atomic_goal
  fail_if_success wp_apply (load (E := ⊤) (ρ := p.code) a 1 n) using [Hw] as v Hv
  wp_apply (load (ρ := p.code) a 1 n) using [Hw] as v ⟨%eq,Hw⟩
  imod Hclose $$ Hw with _
  imodintro
  ipureintro
  exact eq

/- The same physical rule in a safety proof at an explicit mask. -/
/--
info:
□Hi : inv N (a ↦ n)
∗Hw : a ↦ n
⊢ WP (Expr.load a) @ (E \ ↑N) { v => a ↦ n ∗ ⌜v = n⌝ }
-/
#guard_msgs in
theorem readWithin (E : CoPset) (h : nclose N ⊆ E) :
    closed (world p.code) => inv N (a ↦ n) ⊢ WP (Expr.load a) @ E { v => ⌜v = n⌝ } := by
  wp_closed
  iintro #Hi
  iinv Hi with Hw
  show_atomic_goal
  wp_apply (load (ρ := p.code) a 1 n) using [Hw] as v ⟨%eq,Hw⟩
  iframe
  ipureintro
  exact eq

example (e : Expr) :
    closed (world p.code) =>
      inv N (a ↦ n) ∗ WP (Expr.seq (.load a) fun _ => e) { emp } ⊢
        WP (Expr.seq (.load a) fun _ => e) { emp } := by
  wp_closed
  iintro ⟨#Hi,Hwp⟩
  fail_if_success iinv Hi with Hw
  fail_if_success iinv Hi with Hw Hclose
  iexact Hwp

/-- A local assumption for an atomic expression need not pay for its step. -/
example [LogicFor (world p.code)] :
    inv N (a ↦ n) ∗ WP (Expr.load a) { emp } ⊢ WP (Expr.load a) { emp } := by
  iintro ⟨#Hi,Hwp⟩
  fail_if_success iinv Hi with Hw
  fail_if_success iinv Hi with Hw Hclose
  iexact Hwp

/-- Same-mask update on a total goal does not change the result mode. -/
example [LogicFor (world p.code)] (e : Expr) (P : PropH) (E : CoPset) :
    (|={E}=> TWP e @ E { P }) ⊢ TWP e @ E { P } := by
  iintro H
  imod H with H
  iexact H

end Noel.Tests.Atomic
