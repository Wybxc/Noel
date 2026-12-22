import Examples.Shared.Machine

/-! A dispatch client sees a loaded callback. The implementation of the
reference, the descriptor and the recursive entry are all private to the provider. -/
namespace Noel.Shared.Landin
open Cell Iris.BI Iris.Std Noel.Carol

abbrev Zero (ρ : Code) (f : Nat) : PropS :=
  iprop(□ ∀ n, SPEC[world ρ] { emp } (Expr.call f n) {{ v, ⌜v = 0⌝ }})

def dispatch (n : Nat) : Expr := .seq .load fun g => .call g n

theorem applyLoaded {ρ : Code} (n : Nat) :
    WP[world ρ] Expr.load {{ Zero ρ }} ⊢ WP[world ρ] (dispatch n) {{ v, ⌜v = 0⌝ }} := by
  unfold dispatch
  iintro Hread
  wp_apply Hread using [] as g #Hcall
  iapply Hcall
  iempintro

end Noel.Shared.Landin
