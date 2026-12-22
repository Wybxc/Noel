import Examples.Shared.SpinLock

/-! Client code imports the lock API. The protected assertion is a semantic
parameter. A concrete client keeps data and the right to run a callback. -/
namespace Noel.Shared.LockClient
open Cell Ghost SpinLock Iris.BI Iris.Std Noel.Carol
open scoped Noel.Carol.Local

variable [m : Model] [InG User Ticket Memory] [p : Program] {tag : Nat}

theorem roundTrip (P : PropS) (code : p.code tag 0 = some (spin tag)) :
    isLock P ⊢ WP (Expr.seq (.call tag 0) fun _ => .store 0) { emp } := by
  iintro #HL
  wp_apply (acquire P code) using [] as v ⟨Ht,HP⟩
  iapply (release P)
  iframe ∗ #

inductive Payload
def payloadName : Name Payload := ⟨0⟩
variable [InG User Payload Memory]

abbrev dataWord : PropS := own payloadName (Memory.fragment 1)
abbrev payload [c : Local.Logic] (P : Local.Assertion) (f : Local.Expr) : Local.Assertion :=
  P ∗ □ { P } f { P }

abbrev content (f : Expr) : PropS := payload dataWord f

theorem registerAt : uniform => ∀ f : Expr,
    pt 0 ∗ locked ∗ payload dataWord f ⊢ |={⊤}=> isLock (payload dataWord f) := by
  wp_library
  intro f
  exact make (payload dataWord f)

theorem register (f : Expr) :
    pt 0 ∗ locked ∗ content f ⊢ |={⊤}=> isLock (content f) := by
  letI := inWorld (world p.code)
  exact registerAt f

def withLock (tag : Nat) (f : Expr) : Expr :=
  .seq (.call tag 0) fun _ => .seq f fun _ => .store 0

/-- Acquire and release use completed contracts. Hf belongs to the caller's stage. -/
theorem invokeAt (code : p.code tag 0 = some (spin tag)) :
    uniform => ∀ f : Expr,
      isLock (payload dataWord f) ⊢ WP (withLock tag f) { emp } := by
  wp_library
  intro f
  unfold withLock
  iintro #HL
  wp_apply (acquire (payload dataWord f) code) using [] as v ⟨Ht,HR,#Hf⟩
  wp_apply Hf using [HR] as x HR
  have put := release (payload dataWord f)
  unfold payload at put
  wp_apply put using [Ht HR] as z Hz
  iexact Hz

theorem invoke (f : Expr) (code : p.code tag 0 = some (spin tag)) :
    isLock (content f) ⊢ WP (withLock tag f) { emp } := by
  letI := inWorld (world p.code)
  exact invokeAt code f

end Noel.Shared.LockClient
