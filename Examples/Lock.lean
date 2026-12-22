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
abbrev content (ρ : Code) (f : Expr) : PropS :=
  iprop(dataWord ∗ □ SPEC[world ρ] { dataWord } f {{ _, dataWord }})

theorem register (f : Expr) :
    pt 0 ∗ locked ∗ content ρ f ⊢ |={⊤}=> isLock (content ρ f) :=
  make (content ρ f)

def withLock (tag : Nat) (f : Expr) : Expr :=
  .seq (.call tag 0) fun _ => .seq f fun _ => .store 0

theorem invoke (f : Expr) (code : ρ tag 0 = some (spin tag)) :
    isLock (content ρ f) ⊢ WP[world ρ] (withLock tag f) {{ _, emp }} := by
  unfold withLock
  iintro #HL
  wp_apply (acquire (content ρ f) code) using [] as v ⟨Ht,HR,#Hf⟩
  wp_apply Hf using [HR] as x HR
  iapply (release (content ρ f))
  iframe ∗ #
  iunfold content
  iframe ∗ #

end Noel.Shared.LockClient
