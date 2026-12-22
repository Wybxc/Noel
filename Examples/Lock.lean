import Examples.Shared.SpinLock

/-! Client code imports the lock API. The protected assertion is a semantic
parameter. A concrete client keeps data and the right to run a callback. -/
namespace Noel.Shared.LockClient
open Cell SpinLock Iris.BI Iris.Std Noel.Carol

variable {ρ : Code} {tag : Nat}

theorem roundTrip (P : PropS) (code : ρ tag 0 = some (spin tag)) :
    isLock P ⊢ WP[world ρ] (Expr.seq (.call tag 0) fun _ => .store 0) {{ _, emp }} := by
  iintro #HL
  wp_apply (acquire P code) using [] as v ⟨Ht,HP⟩
  iapply (release P)
  iframe ∗ #

abbrev dataWord : PropS := V.own (frag .payload 1)
abbrev contentAt (σ : Canon.Stage (world ρ)) (f : Expr) : PropS :=
  iprop(dataWord ∗ □ SPEC[σ] { dataWord } f {{ _, dataWord }})

abbrev content (ρ : Code) (f : Expr) : PropS :=
  iprop(dataWord ∗ □ SPEC[world ρ] { dataWord } f {{ _, dataWord }})

theorem registerAt (σ : Canon.Stage (world ρ)) (f : Expr) :
    pt 0 ∗ locked ∗ contentAt σ f ⊢ |={⊤}=> isLock (contentAt σ f) :=
  make (contentAt σ f)

theorem register (f : Expr) :
    pt 0 ∗ locked ∗ content ρ f ⊢ |={⊤}=> isLock (content ρ f) :=
  registerAt (ρ := ρ) .closed f

def withLock (tag : Nat) (f : Expr) : Expr :=
  .seq (.call tag 0) fun _ => .seq f fun _ => .store 0

/-- An unfinished callback can travel through a lock. Its stage remains
part of the protected payload and of the result after invocation. -/
theorem invokeAt (σ : Canon.Stage (world ρ)) (f : Expr) (code : ρ tag 0 = some (spin tag)) :
    isLock (contentAt σ f) ⊢ WP[σ] (withLock tag f) {{ _, emp }} := by
  unfold withLock
  iintro #HL
  wp_apply (acquire (contentAt σ f) code) using [] as v ⟨Ht,HR,#Hf⟩
  wp_apply Hf using [HR] as x HR
  have put := release (ρ := ρ) (contentAt σ f)
  unfold contentAt at put
  wp_apply put using [Ht HR] as z Hz
  iexact Hz

theorem invoke (f : Expr) (code : ρ tag 0 = some (spin tag)) :
    isLock (content ρ f) ⊢ WP[world ρ] (withLock tag f) {{ _, emp }} :=
  invokeAt .closed f code

end Noel.Shared.LockClient
