import Examples.Shared.Machine

/-! A dispatch client sees a loaded callback. The implementation of the
reference, the descriptor and the recursive entry are all private to the provider. -/
namespace Noel.Shared.Landin
open Cell Iris.BI Iris.Std Noel.Carol
open scoped Noel.Carol.Local

variable [m : Model] [p : Program]

def dispatch (n : Nat) : Expr := .seq .load fun g => .call g n

abbrev ReturnsZero : library (world p.code) => Nat → PropS := by
  wp_library
  exact fun f => □ ∀ n, { emp } (f n) { v => ⌜v = 0⌝ }

theorem applyLoaded :
    library (world p.code) => ∀ (n : Nat),
      WP Expr.load { f => ReturnsZero f } ⊢ WP (dispatch n) { v => ⌜v = 0⌝ } := by
  wp_library
  intro n
  unfold dispatch
  iintro Hread
  wp_apply Hread using [] as g #Hcall
  iapply Hcall
  iempintro

end Noel.Shared.Landin
