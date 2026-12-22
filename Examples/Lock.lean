import Examples.Shared.SpinLock

/-! Client code imports the lock API. The protected assertion is a semantic
parameter. A concrete client keeps data and the right to run a callback. -/
namespace Noel.Shared.LockClient
open Cell SpinLock Iris.BI Iris.Std Noel.Carol
open scoped Noel.Carol.Local

variable [p : Program] {tag : Nat}

theorem roundTrip (P : PropS) (code : p.code tag 0 = some (spin tag)) :
    isLock P ⊢ WP (Expr.seq (.call tag 0) fun _ => .store 0) { emp } := by
  iintro #HL
  wp_apply (acquire P code) using [] as v ⟨Ht,HP⟩
  iapply (release P)
  iframe ∗ #

abbrev dataWord : PropS := V.own (frag .payload 1)
abbrev contentAt (σ : Canon.Stage (world p.code)) (f : Expr) : PropS :=
  letI := Local.ofStage σ
  dataWord ∗ □ { dataWord } f { dataWord }

abbrev content (f : Expr) : PropS := contentAt .closed f

theorem registerAt (σ : Canon.Stage (world p.code)) (f : Expr) :
    pt 0 ∗ locked ∗ contentAt σ f ⊢ |={⊤}=> isLock (contentAt σ f) :=
  make (contentAt σ f)

theorem register (f : Expr) :
    pt 0 ∗ locked ∗ content f ⊢ |={⊤}=> isLock (content f) :=
  registerAt .closed f

def withLock (tag : Nat) (f : Expr) : Expr :=
  .seq (.call tag 0) fun _ => .seq f fun _ => .store 0

/-- An unfinished callback can travel through a lock. Its stage remains
part of the protected payload and of the result after invocation. -/
theorem invokeAt (σ : Canon.Stage (world p.code)) (f : Expr) (code : p.code tag 0 = some (spin tag)) :
    letI := Local.ofStage σ
    isLock (contentAt σ f) ⊢ WP (withLock tag f) { emp } := by
  letI := Local.ofStage σ
  unfold withLock
  iintro #HL
  wp_apply (acquire (contentAt σ f) code) using [] as v ⟨Ht,HR,#Hf⟩
  wp_apply Hf using [HR] as x HR
  have put := release (contentAt σ f)
  unfold contentAt at put
  wp_apply put using [Ht HR] as z Hz
  iexact Hz

theorem invoke (f : Expr) (code : p.code tag 0 = some (spin tag)) :
    isLock (content f) ⊢ WP (withLock tag f) { emp } :=
  invokeAt .closed f code

end Noel.Shared.LockClient
