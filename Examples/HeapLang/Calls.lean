import Examples.Twice
import Noel.HeapLang

/-! Link the generic twice client with a HeapLang closure. Its physical
implementation returns its input and leaves the entire heap untouched. -/
namespace Noel.HeapLang.Calls
open Jingle.BI Jingle.Std Carol
open scoped Carol.Local

variable {ρ : Code} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World (lang ρ) A) {tag : Nat} {capture : Val}
variable (P : Val → A) (code : ∀ x, ρ tag capture x = some (.ret x))
include code

theorem identity :
    closed w => (⊢ Examples.Preserves (Expr.call (.closure tag capture)) P) := by
  wp_closed
  istart
  imodintro
  iintro %x Hx
  iapply (wp_pure_step w (entry (code x)))
  wp_ret
  iexact Hx

theorem identityTotal (x : Val) :
    closed w => P x ⊢ TWP (Expr.call (.closure tag capture) x) { y => P y } := by
  wp_closed
  iintro HP
  iapply (twp_pure_step w (entry (code x)))
  wp_ret
  iexact HP

theorem linked (x : Val) :
    let f := Val.closure tag capture
    closed w => P x ⊢ WP (f (f x)) { v => P v } := by
  intro f
  wp_closed
  exact BI.entails_trans BI.emp_sep.mpr
    (BI.entails_trans (BI.sep_mono (identity w P code) BI.entails_refl)
      (Examples.twice (Expr.call f) P x))

variable (x : Val) (h : State)

theorem safeCalls :
    let f := Val.closure tag capture
    (lang ρ).Safe (.seq (.call f x) (.call f)) h (fun y => y = x) := by
  letI : Model := singleHeap
  intro f
  exact safe h (Complete.trans (Noel.BI.pure_intro rfl)
    (linked (world ρ) (fun y => ⌜y = x⌝) code x))

theorem totalIdentity :
    (lang ρ).Total (.call (.closure tag capture) x) h (fun y => y = x) := by
  letI : Model := singleHeap
  exact total h (Complete.trans (Noel.BI.pure_intro rfl)
    (identityTotal (world ρ) (fun y => ⌜y = x⌝) code x))

end Noel.HeapLang.Calls
