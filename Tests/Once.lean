import Examples.HeapLang.Once.Client

/-! Keep the consumer independent of the storage implementation. -/
namespace Noel.Tests.Once
open HeapLang HeapLang.Once Jingle.BI Jingle.Std Carol
open scoped Carol.Local

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A] [Noel.BIAffine A]
variable {ρ : Code} {w : World (lang ρ) A} (b : Slot w) (Φ : Val → Val → A)

/- Clients can mention the offer in a closed contract without repeating the world selection. -/
example (k : b.Key) (a f n : Val) :
    closed w =>
      b.shared k a f ∗ offer (b.names k) f Φ ⊢ WP (tryRun a f n) { r => outcome b k (Φ n) r } := by
  wp_closed
  exact tryRun_spec b Φ k a f n

open Lean Elab Tactic in
local elab "show_slot_goal" : tactic => withMainContext do
  logInfo (← getMainTarget)

/- Agreement rewrites the payload type, leaving a separate input for the callback. -/
/--
info:
□Hname : b.names k P
□Hjob : ∀ n, { P } (f n) { v => Φ n v ∗ P }
∗Hdata : P
⊢ WP (f n) { v => Φ n v }
-/
#guard_msgs in
theorem callback [LogicFor w] (k : b.Key) (f n : Val) :
    offer (b.names k) f Φ ∗ grant (b.names k) ⊢ WP (f n) { v => Φ n v } := by
  iintro ⟨⟨%P,#Hname,#Hjob⟩,%Q,Hreceipt,Hdata⟩
  fail_if_success wp_apply Hjob using [Hdata] as v H
  ihave Hagree := b.agree k P Q $$ [$Hname $Hreceipt]
  icases Hagree with %eq
  subst Q
  fail_if_success wp_apply Hjob using [] as v H
  show_slot_goal
  wp_apply Hjob using [Hdata] as v ⟨HΦ,_⟩
  fail_if_success iclear Hdata
  iexact HΦ

/-- A different key, a missing offer or a different callback address
cannot discharge this call. Each failure must restore the local context. -/
theorem keys (k _other : b.Key) (a f _g n : Val) [LogicFor w] :
    b.shared k a f ∗ offer (b.names k) f Φ ⊢ WP (tryRun a f n) { r => outcome b k (Φ n) r } := by
  iintro ⟨Hs,Hoffer⟩
  fail_if_success wp_apply (tryRun_spec b Φ _other a f n) using [Hs Hoffer] as v H
  fail_if_success wp_apply (tryRun_spec b Φ k a f n) using [Hs] as v H
  fail_if_success wp_apply (tryRun_spec b Φ k a _g n) using [Hs Hoffer] as v H
  wp_apply (tryRun_spec b Φ k a f n) using [Hs Hoffer] as v H
  iexact H

end Noel.Tests.Once
