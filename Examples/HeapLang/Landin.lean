import Examples.HeapLang.Landin.Interface

/-! Allocate a reference and write a closure that captures that very
reference. Every recursive call obtains its target from the heap. -/
namespace Noel.HeapLang.Landin
open Jingle.BI Jingle.Std Carol
open scoped Carol.Local

def ns : Namespace := nroot.@(20 : Nat)

def rhs (next : Nat → Nat) (a : Val) : Nat → Expr
  | 0 => .ret 0
  | n + 1 => dispatch a (next n)

def implementation (next : Nat → Nat) (a : Val) : Val → Expr
  | .nat n => rhs next a n
  | _ => .ret .unit

def knot (tag n : Nat) : Expr :=
  .seq (.alloc .unit) fun a =>
  .seq (.store a (.closure tag a)) fun _ =>
  dispatch a n

variable [m : Model]

abbrev ref (a f : Val) : PropH := inv ns (a ↦ f)
abbrev loaded (a f g : Val) : PropH := ⌜g = f⌝ ∗ ref a f

theorem representable (a f g : Val) : Storable (loaded a f g) (loaded a f g) := inferInstance

theorem install (a f : Val) : a ↦ f ⊢ |={⊤}=> ref a f :=
  inv_alloc ⊤ ns (a ↦ f)

variable [p : Program]

theorem fetch (a f : Val) :
    closed (world p.code) => ref a f ⊢ TWP (Expr.load a) { g => ⌜g = f⌝ } := by
  wp_closed
  iintro #Hr
  iinv Hr with Ha
  wp_load Ha
  isplitr []
  · iexact Ha
  ipureintro
  rfl

theorem checkBody [LogicFor (world p.code)] (next : Nat → Nat) (a f : Val) (x : Nat) :
    (∀ n : Nat, { ref a f } (f (Val.nat n)) { v => ⌜v = 0⌝ }) ∗ ref a f ⊢
      WP (rhs next a x) { v => ⌜v = 0⌝ } := by
  iintro ⟨#IH,#Hr⟩
  cases x with
  | zero =>
    rw [rhs]
    wp_ret
    ipureintro
    rfl
  | succ n =>
    rw [rhs, dispatch]
    wp_apply (fetch a f) using [] as g %hg
    subst g
    iapply IH
    iframe #

variable {next : Nat → Nat} {tag : Nat}
variable (code : ∀ a n, p.code tag a (.nat n) = some (rhs next a n))
include code

theorem call (a : Val) (n : Nat) :
    closed (world p.code) => ref a (.closure tag a) ⊢
      WP (Expr.call (.closure tag a) (.nat n)) { v => ⌜v = 0⌝ } :=
  recursive_spec (world p.code) ⊤ (fun j => Expr.call (.closure tag a) (.nat j))
    (rhs next a) (fun _ => ref a (.closure tag a)) (fun _ v => ⌜v = 0⌝)
    (fun j => entry (code a j)) (fun [_] => checkBody next a (.closure tag a)) n

theorem realize (a g : Val) :
    closed (world p.code) => loaded a (.closure tag a) g ⊢ ReturnsZero g := by
  wp_closed
  iintro ⟨%hg,#Hr⟩
  subst g
  iintro %n
  imodintro
  iintro _
  iapply (call code a n)
  iframe #

theorem loadCallback (a : Val) :
    closed (world p.code) => ref a (.closure tag a) ⊢
      WP (Expr.load a) { g => ReturnsZero g } := by
  wp_closed
  iintro #Hr
  wp_apply (fetch a (.closure tag a)) using [] as g %hg
  iapply (realize code a g)
  iunfold loaded
  iframe #
  ipureintro
  exact hg

/-- No descent condition on `next` is needed for safety. Choosing `Nat.succ`
repeats each positive argument. Choosing `id` counts down. -/
theorem run (n : Nat) :
    closed (world p.code) => emp ⊢ WP (knot tag n) { v => ⌜v = 0⌝ } := by
  wp_closed
  unfold knot
  iintro _
  wp_alloc a as Ha
  wp_store Ha
  imod (install a (.closure tag a)) $$ Ha with Hr
  iapply (applyLoaded a n)
  iapply (loadCallback code a)
  iexact Hr

end Noel.HeapLang.Landin
