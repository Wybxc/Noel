import Examples.Shared.Machine

/-! Proof-mode boundaries for updates and atomic access. -/
namespace Noel.Tests.Atomic
open Cell Shared Iris.BI Iris.Std Carol
open scoped Noel.Carol.Local
variable [m : Model] [p : Program] (N : Namespace) (n : Nat)

open Lean Elab Tactic in
local elab "show_atomic_goal" : tactic => withMainContext do
  logInfo (← getMainTarget)

/- A linear return capability and a reduced mask until the load finishes. -/
/--
info:
□Hi : inv N (pt n)
∗Hw : pt n
∗Hclose : pt n ={⊤ \ ↑N,⊤}=∗ emp
⊢ TWP Expr.load @ (⊤ \ ↑N) { v => |={⊤ \ ↑N,⊤}=> ⌜v = n⌝ }
-/
#guard_msgs in
theorem totalRead :
    closed (world p.code) => inv N (pt n) ⊢ TWP Expr.load { v => ⌜v = n⌝ } := by
  wp_library
  iintro #Hi
  iinv Hi with Hw Hclose
  show_atomic_goal
  fail_if_success wp_apply (read (E := ⊤) n) using [Hw] as v Hv
  wp_apply (read n) using [Hw] as v ⟨%eq,Hw⟩
  imod Hclose $$ Hw with _
  imodintro
  ipureintro
  exact eq

/- The same physical rule in a safety proof at an explicit mask. -/
/--
info:
□Hi : inv N (pt n)
∗Hw : pt n
⊢ WP Expr.load @ (E \ ↑N) { v => pt n ∗ ⌜v = n⌝ }
-/
#guard_msgs in
theorem readWithin (E : CoPset) (h : nclose N ⊆ E) :
    closed (world p.code) => inv N (pt n) ⊢ WP Expr.load @ E { v => ⌜v = n⌝ } := by
  wp_library
  iintro #Hi
  iinv Hi with Hw
  show_atomic_goal
  wp_apply (read n) using [Hw] as v ⟨%eq,Hw⟩
  iframe
  ipureintro
  exact eq

example (e : Expr) :
    closed (world p.code) =>
      inv N (pt n) ∗ WP (Expr.seq .load fun _ => e) { emp } ⊢
        WP (Expr.seq .load fun _ => e) { emp } := by
  wp_library
  iintro ⟨#Hi,Hwp⟩
  fail_if_success iinv Hi with Hw
  fail_if_success iinv Hi with Hw Hclose
  iexact Hwp

/-- A local assumption for an atomic expression need not pay for its step. -/
example :
    library (world p.code) => inv N (pt n) ∗ WP Expr.load { emp } ⊢ WP Expr.load { emp } := by
  wp_library
  iintro ⟨#Hi,Hwp⟩
  fail_if_success iinv Hi with Hw
  fail_if_success iinv Hi with Hw Hclose
  iexact Hwp

/-- Same-mask update on a total goal does not change the result mode. -/
example :
    library (world p.code) => ∀ (e : Expr) (P : PropS) (E : CoPset),
      (|={E}=> TWP e @ E { P }) ⊢ TWP e @ E { P } := by
  wp_library
  intro e P E
  iintro H
  imod H with H
  iexact H

end Noel.Tests.Atomic
