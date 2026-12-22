import Examples.Shared.SpinLock

/-! Client code imports the lock API. The protected assertion is a semantic
parameter. A concrete client keeps data and the right to run a callback. -/
namespace Noel.Shared.LockClient
open Cell Ghost SpinLock Iris.BI Iris.Std Noel.Carol
open scoped Noel.Carol.Local

variable [m : Model] [InG resources Ticket Memory] [p : Program] {tag : Nat}

theorem roundTrip (P : PropS) (code : p.code tag 0 = some (spin tag)) :
    library (world p.code) =>
      isLock P ⊢ WP (Expr.seq (.call tag 0) fun _ => .store 0) { emp } := by
  wp_library
  iintro #HL
  wp_apply (acquire P code) using [] as v ⟨Ht,HP⟩
  wp_apply (release P) using [Ht HP] as v H
  iexact H

inductive Payload
def payloadName : Name Payload := ⟨0⟩
variable [InG resources Payload Memory]

abbrev dataWord : PropS := own payloadName (Memory.fragment 1)
abbrev payload [c : Local.Logic] (P : Local.Assertion) (f : Local.Expr) : Local.Assertion :=
  P ∗ □ { P } f { P }

def withLock (tag : Nat) (f : Expr) : Expr :=
  .seq (.call tag 0) fun _ => .seq f fun _ => .store 0

theorem register :
    library (world p.code) => ∀ (f : Expr),
      pt 0 ∗ locked ∗ payload dataWord f ⊢ |={⊤}=> isLock (payload dataWord f) := by
  wp_library
  intro f
  exact make (payload dataWord f)

/-- Acquire and release use completed contracts. Hf uses the caller's assumptions. -/
theorem invoke (code : p.code tag 0 = some (spin tag)) :
    library (world p.code) => ∀ f : Expr,
      isLock (payload dataWord f) ⊢ WP (withLock tag f) { emp } := by
  wp_library
  intro f
  unfold withLock
  iintro #HL
  wp_apply (acquire (payload dataWord f) code) using [] as v ⟨Ht,HR,#Hf⟩
  wp_apply Hf using [HR] as x HR
  wp_apply (release (payload dataWord f)) using [Ht HR] as z Hz
  iexact Hz

end Noel.Shared.LockClient
