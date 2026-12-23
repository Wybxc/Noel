import Noel.HeapLang

/-! The client receives a callback. It does not need to know which closure
is stored, where the invariant is, or how the recursive proof closes. -/
namespace Noel.HeapLang.Landin
open Jingle.BI Jingle.Std Carol
open scoped Carol.Local

def dispatch (a : Val) (n : Nat) : Expr :=
  .seq (.load a) fun g => .call g (.nat n)

variable [m : Model] [p : Program] [LogicFor (world p.code)]

abbrev ReturnsZero (g : Val) : PropH :=
  □ ∀ n : Nat, { emp } (g (Val.nat n)) { v => ⌜v = 0⌝ }

theorem applyLoaded (a : Val) (n : Nat) :
    WP (Expr.load a) { g => ReturnsZero g } ⊢ WP (dispatch a n) { v => ⌜v = 0⌝ } := by
  unfold dispatch
  iintro Hread
  wp_apply Hread using [] as g #Hcall
  iapply Hcall
  iempintro

end Noel.HeapLang.Landin
