import Noel.HeapLang
namespace Noel.HeapLang.Tests
open Jingle.BI Jingle.Std Carol HeapLang
open scoped Carol.Local
variable [m : Model] [p : Program] [LogicFor (world p.code)] (a v u : Val) (q : Rat) (E : CoPset)

/- The indexed environment recovers both calling and sequencing from
HeapLang. Its two calls share the same contract and thread the resource. -/
example (f x : Val) (P : Val → PropH) :
    (∀ y, { P y } (f y) { r => P r }) ∗ P x ⊢ WP (f (f x)) { r => P r } := by
  iintro ⟨#Hf,Hx⟩
  wp_apply Hf using [Hx] as y Hy
  iapply Hf
  iexact Hy

/-- info: a ↦ v ⊢ WP (Expr.load a) @ E { r => ⌜r = v⌝ ∗ a ↦ v } : Prop -/
#guard_msgs in
#check a ↦ v ⊢ WP (Expr.load a) @ E { r => ⌜r = v⌝ ∗ a ↦ v }

/-- info: a ↦{1 / 2} v : PropH -/
#guard_msgs in
#check (a ↦{1/2} v : PropH)

example : (fun x ↦ x : Nat → Nat) 1 = 1 := rfl

example : a ↦{q} v ⊢ WP (Expr.seq (.load a) Expr.ret) @ E { r => ⌜r = v⌝ ∗ a ↦{q} v } := by
  iintro H
  wp_load H
  wp_ret
  iframe
  ipureintro
  rfl

example : emp ⊢ TWP (Expr.seq (.alloc v) fun b => .seq (.store b u) fun _ => .load b)
    { r => ⌜r = u⌝ } := by
  iintro _
  wp_alloc b as Hb
  wp_store Hb
  wp_load Hb
  ipureintro
  rfl

example : a ↦ v ⊢ TWP (Expr.seq (.ret a) fun b => .seq (.ret b) fun c => .free c)
    { r => ⌜r = .unit⌝ } := by
  iintro H
  wp_pures
  wp_free H
  ipureintro
  rfl
example (code : p.code 42 a v = some (.ret v)) :
    emp ⊢ WP (Expr.call (.closure 42 a) v) { r => ⌜r = v⌝ } := by
  iintro _
  wp_call code
  wp_ret
  ipureintro
  rfl

-- Failure preserves the spatial context. No implicit search across cells.
example (b : Val) : a ↦ v ∗ b ↦ u ⊢ WP (Expr.load a) { a ↦ v ∗ b ↦ u } := by
  iintro ⟨Ha,Hb⟩
  fail_if_success wp_load Hb
  wp_load Ha
  iframe

example : a ↦ v ⊢ TWP (Expr.store a u) { a ↦ u } := by
  iintro H
  ihave ⟨Hl,Hr⟩ := split_read a v $$ [$H]
  fail_if_success wp_store Hl
  ihave H := join_read a v $$ [$Hl $Hr]
  wp_store H
  iexact H

example : a ↦ v ⊢ TWP (Expr.cas a v u) @ E { r => ⌜r = v⌝ ∗ a ↦ u } := by
  iintro H
  wp_cas H
  isimp only [ite_true] at H
  iframe
  ipureintro
  rfl

end Noel.HeapLang.Tests
