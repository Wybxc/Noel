import Examples.Once.Client

/-! Keep the consumer independent of the storage implementation. -/
namespace Noel.Tests.Once
open Noel.Once Cell Iris.BI Iris.Std Carol
open scoped Carol.Local

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A] [Noel.Affine A]
variable {ρ : Code} {w : World (lang ρ) A} (b : Slot w) (Φ : Nat → Nat → A)

/- Clients can mention the offer in a closed contract with no Ambient binder. -/
example (k : b.Key) (f n : Nat) :
    letI := Local.ofWorld w
    b.shared k f ∗ offer (b.names k) f Φ ⊢ WP (tryRun f n) { r => outcome b k (Φ n) r } := by
  letI := inWorld w
  exact tryRun_spec b Φ k f n

open Lean Elab Tactic in
local elab "show_slot_goal" : tactic => withMainContext do
  logInfo (← getMainTarget)

/- Agreement rewrites the payload type, leaving a separate input for the callback. -/
/--
info:
□Hname : b.names k P
□Hjob : ∀ n, { P } (f n) { v => Φ n v ∗ P }
∗Hreceipt : b.names k P
∗Hdata : P
⊢ WP (f n) { v => Φ n v }
-/
#guard_msgs in
theorem callback : uniform w => ∀ (k : b.Key) (f n : Nat),
    offer (b.names k) f Φ ∗ grant (b.names k) ⊢ WP (f n) { v => Φ n v } := by
  wp_library
  intro k f n
  iintro ⟨⟨%P,#Hname,#Hjob⟩,%Q,Hreceipt,Hdata⟩
  fail_if_success wp_apply Hjob using [Hdata] as v H
  ihave %eq := b.agree k P Q $$ [$Hname $Hreceipt]
  subst Q
  fail_if_success wp_apply Hjob using [] as v H
  show_slot_goal
  wp_apply Hjob using [Hdata] as v ⟨HΦ,_⟩
  fail_if_success iclear Hdata
  iexact HΦ

/-- A different key, a missing offer or a different callback address
cannot discharge this call. Each failure must restore the local context. -/
theorem keys : uniform w => ∀ (k _other : b.Key) (f _g n : Nat),
    b.shared k f ∗ offer (b.names k) f Φ ⊢ WP (tryRun f n) { r => outcome b k (Φ n) r } := by
  wp_library
  intro k other f g n
  iintro ⟨Hs,Hoffer⟩
  fail_if_success wp_apply (tryRun_spec b Φ other f n) using [Hs Hoffer] as v H
  fail_if_success wp_apply (tryRun_spec b Φ k f n) using [Hs] as v H
  fail_if_success wp_apply (tryRun_spec b Φ k g n) using [Hs Hoffer] as v H
  wp_apply (tryRun_spec b Φ k f n) using [Hs Hoffer] as v H
  iexact H

end Noel.Tests.Once
