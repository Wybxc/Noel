import Studies.Modularity.Ambient
import Examples.Lock

/-! The same binder in a machine with a scoped default world. -/
namespace Noel.Study.Lock
open Cell Shared Shared.SpinLock Shared.LockClient Carol Iris.BI
open scoped Carol.Local

abbrev payload [c : Local.Logic] (P : Local.Assertion) (f : Local.Expr) : Local.Assertion :=
  P ∗ □ { P } f { P }

variable [p : Program] {tag : Nat}

/-- Acquire and release use completed contracts. Hf belongs to the caller's stage. -/
theorem runLocked (code : p.code tag 0 = some (spin tag)) :
    uniform (world p.code) => ∀ f : Expr,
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

example (f : Expr) (code : p.code tag 0 = some (spin tag)) :
    isLock (content f) ⊢ WP (withLock tag f) { emp } := by
  letI := inWorld (world p.code)
  exact runLocked code f

end Noel.Study.Lock
