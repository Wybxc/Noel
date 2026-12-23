import Examples.HeapLang.Linked
import Examples.HeapLang.Atomic.Counter
/-! Real proof states in the shared heap language. -/
open Lean Elab Tactic in
local elab "show_goal" : tactic => withMainContext do
  logInfo (← getMainTarget)

namespace Noel.HeapLang
open SpinLock Lock Jingle.BI Jingle.Std Noel.Carol
open scoped Noel.Carol.Local
variable [m : Model] [p : Program] {tag : Nat} (a : Val)

/--
info:
□HL : isLock a (payload P f)
∗Ht : locked a
∗HR : P
□Hf : { P } f { P }
⊢ WP (f.seq fun x => Expr.store a 0) { emp }
-/
#guard_msgs in
example [LogicFor (world p.code)] (P : PropH)
    (f : Expr) (code : p.code tag a .unit = some (spin tag a)) :
    isLock a (payload P f) ⊢ WP (withLock tag a f) { emp } := by
  unfold withLock
  iintro #HL
  wp_apply (acquire a (payload P f) code) using [] as v ⟨Ht,HR,#Hf⟩
  show_goal
  wp_apply Hf using [HR] as x HR
  wp_apply (release a (payload P f)) using [Ht HR] as z Hz
  iexact Hz

/--
info:
□Hcall : ∀ n, { emp } (g (Val.nat n)) { v => ⌜v = 0⌝ }
⊢ WP (g (Val.nat n)) { v => ⌜v = 0⌝ }
-/
#guard_msgs in
example [LogicFor (world p.code)] (n : Nat) :
    WP (Expr.load a) { g => Landin.ReturnsZero g } ⊢ WP (Landin.dispatch a n) { v => ⌜v = 0⌝ } := by
  unfold Landin.dispatch
  iintro Hread
  wp_apply Hread using [] as g #Hcall
  show_goal
  iapply Hcall
  iempintro

open Counter Ghost in
/--
info:
□Hs : shared γ b a
∗Hf : ticket γ false
⊢ WP (b.inc a) { v => ⌜result v⌝ }
-/
#guard_msgs in
example [InG resources Contribution (Heap.Resource Bool Nat)] (γ : Name Contribution) (b : Counter p.code) :
    closed (world p.code) =>
      shared γ b a ∗ ticket γ true ∗ ticket γ false ⊢
        WP (Counter.race b.inc a) { v => ⌜result v⌝ } := by
  wp_closed
  unfold Counter.race
  iintro ⟨#Hs,Ht,Hf⟩
  ihave Hchild := child γ b a $$ [$Hs $Ht]
  wp_fork Hchild
  show_goal
  wp_apply (worker γ b a false) using [Hf] as v ⟨%h,_⟩
  ipureintro
  exact h

open Traversal in
/--
info:
□Hf : ∀ x, { R } (f x) { y => ⌜y = g x⌝ ∗ R }
∗HR : R
⊢ WP (f x) { y => ⌜y = g x⌝ ∗ R }
-/
#guard_msgs in
example [LogicFor (world p.code)] (f : Val → Expr) (g : Val → Val) (x : Val) (R : PropH) :
    Callback f g R ∗ R ⊢ WP (f x) { y => ⌜y = g x⌝ ∗ R } := by
  iintro ⟨#Hf, HR⟩
  show_goal
  iapply Hf
  iexact HR

end Noel.HeapLang
