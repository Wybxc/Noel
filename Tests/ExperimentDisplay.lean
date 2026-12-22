import Examples
/-! Keep one actual proof state from each experiment under test. -/
open Noel
open Lean Elab Tactic in
local elab "show_goal" : tactic => withMainContext do
  logInfo (← getMainTarget)

namespace Noel.Shared
open Cell SpinLock LockClient Iris.BI Iris.Std Noel.Carol
open scoped Noel.Carol.Local
variable [m : Model] [p : Program] {tag : Nat}

/--
info:
□HL : isLock (payload dataWord f)
∗Ht : locked
∗HR : dataWord
□Hf : { dataWord } f { dataWord }
⊢ WP (f.seq fun x => Expr.store 0) { emp }
-/
#guard_msgs in
example [Ghost.InG resources Ticket Memory] [Ghost.InG resources Payload Memory]
    (f : Expr) (code : p.code tag 0 = some (spin tag)) :
    library (world p.code) =>
      isLock (payload dataWord f) ⊢ WP (withLock tag f) { emp } := by
  wp_library
  unfold withLock
  iintro #HL
  wp_apply (acquire (payload dataWord f) code) using [] as v ⟨Ht,HR,#Hf⟩
  show_goal
  wp_apply Hf using [HR] as x HR
  wp_apply (release (payload dataWord f)) using [Ht HR] as z Hz
  iexact Hz

/--
info:
□Hcall : ∀ n, { emp } (g n) { v => ⌜v = 0⌝ }
⊢ WP (g n) { v => ⌜v = 0⌝ }
-/
#guard_msgs in
example :
    library (world p.code) => ∀ (n : Nat),
      WP Expr.load { g => Landin.ReturnsZero g } ⊢ WP (Landin.dispatch n) { v => ⌜v = 0⌝ } := by
  wp_library
  intro n
  unfold Landin.dispatch
  iintro Hread
  wp_apply Hread using [] as g #Hcall
  show_goal
  iapply Hcall
  iempintro

open Counter in
/--
info:
□Hs : shared
∗Hf : ticket false
⊢ WP (tag 0) { v => ⌜1 ≤ v ∧ v ≤ 2⌝ }
-/
#guard_msgs in
example [Ghost.InG resources Contribution Memory] (code : p.code tag 0 = some (loop tag)) :
    closed (world p.code) =>
      shared ∗ ticket true ∗ ticket false ⊢
        WP (Counter.race tag) { v => ⌜1 ≤ v ∧ v ≤ 2⌝ } := by
  wp_library
  unfold Counter.race
  iintro ⟨#Hs,Ht,Hf⟩
  wp_apply (Counter.child code) using [Ht] as z %hz
  show_goal
  wp_apply (worker false code) using [Hf] as v ⟨%h,_⟩
  ipureintro
  exact h

end Noel.Shared

namespace Noel.Traversal
open Iris.BI Iris.Std Noel.Carol Noel.Canon
open scoped Noel.Carol.Local
variable {m : MapOp} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World (lang m) A) (R : A)

/--
info:
□Hf : ∀ x, { R } (f x) { y => ⌜y = g x⌝ ∗ R }
∗HR : R
⊢ WP (f x) { y => ⌜y = g x⌝ ∗ R }
-/
#guard_msgs in
example :
    library w => ∀ (f : Tree → Expr) (g : Tree → Tree) (x : Tree),
      Callback f g R ∗ R ⊢ WP (f x) { y => ⌜y = g x⌝ ∗ R } := by
  wp_library
  intro f g x
  iintro ⟨#Hf, HR⟩
  show_goal
  iapply Hf
  iexact HR

end Noel.Traversal
