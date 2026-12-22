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
□HL : V.withCode (content f) fun c => V.token ns (body c)
∗Ht : locked
∗HR : dataWord
□Hf : { dataWord } f { dataWord }
⊢ WP (f.seq fun x => Expr.store 0) { emp }
-/
#guard_msgs in
example [Ghost.InG User Ticket Memory] [Ghost.InG User Payload Memory]
    (f : Expr) (code : p.code tag 0 = some (spin tag)) :
    isLock (content f) ⊢ WP (withLock tag f) { emp } := by
  unfold withLock
  iintro #HL
  wp_apply (acquire (content f) code) using [] as v ⟨Ht,HR,#Hf⟩
  show_goal
  wp_apply Hf using [HR] as x HR
  have put := release (content f)
  unfold content payload at put
  wp_apply put using [Ht HR] as z Hz
  iexact Hz

/--
info:
□Hcall : ∀ n, { emp } (g n) { v => ⌜v = 0⌝ }
⊢ WP (g n) { v => ⌜v = 0⌝ }
-/
#guard_msgs in
example (n : Nat) :
    WP Expr.load { g => Landin.ReturnsZero g } ⊢ WP (Landin.dispatch n) { v => ⌜v = 0⌝ } := by
  unfold Landin.dispatch
  iintro Hread
  wp_apply Hread using [] as g #Hcall
  show_goal
  iapply Hcall
  iempintro

open Counter in
/--
info:
□Hs : V.inv Counter.ns row
∗Hf : ticket false
⊢ WP (tag 0) { v => ⌜1 ≤ v ∧ v ≤ 2⌝ }
-/
#guard_msgs in
example [Ghost.InG User Contribution Memory] (code : p.code tag 0 = some (loop tag)) :
    shared ∗ ticket true ∗ ticket false ⊢
      WP (Counter.race tag) { v => ⌜1 ≤ v ∧ v ≤ 2⌝ } := by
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
example : uniform w => ∀ (f : Tree → Expr) (g : Tree → Tree) (x : Tree),
    Callback f g R ∗ R ⊢ WP (f x) { y => ⌜y = g x⌝ ∗ R } := by
  wp_library
  intro f g x
  iintro ⟨#Hf, HR⟩
  show_goal
  iapply Hf
  iexact HR

end Noel.Traversal
