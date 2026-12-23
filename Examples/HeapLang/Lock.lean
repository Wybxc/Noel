import Examples.HeapLang.SpinLock
import Examples.HeapLang.Map

/-! Two threads share a dynamically allocated lock. Its payload includes
a separate data cell and the right to run a recursive copy on that cell. -/
namespace Noel.HeapLang.Lock
open SpinLock Jingle.BI Jingle.Std Carol
open scoped Carol.Local

def withLock (tag : Nat) (a : Val) (e : Expr) : Expr :=
  .seq (.call (.closure tag a) .unit) fun _ =>
  .seq e fun _ => .store a 0

def race (tag : Nat) (a : Val) (e : Expr) : Expr :=
  .seq (.fork (withLock tag a e)) fun _ => withLock tag a e

def copyInPlace (copyTag : Nat) (d : Val) : Expr :=
  .seq (.load d) fun x =>
  .seq (.call (.closure copyTag .unit) x) fun y => .store d y

def program (tag copyTag : Nat) (x : Val) : Expr :=
  .seq (.alloc 0) fun a =>
  .seq (.alloc x) fun d =>
  race tag a (copyInPlace copyTag d)

abbrev payload [c : Local.Logic] (P : Local.Assertion) (e : Local.Expr) : Local.Assertion :=
  P ∗ □ { P } e { P }

variable [m : Model] [p : Program] {tag copyTag : Nat}

theorem invoke [LogicFor (world p.code)] (P : PropH) (e : Expr) (a : Val)
    (code : p.code tag a .unit = some (spin tag a)) :
    isLock a (payload P e) ⊢ WP (withLock tag a e) { emp } := by
  unfold withLock
  iintro #HL
  wp_apply (acquire a (payload P e) code) using [] as r ⟨Ht,HP,#Hcall⟩
  wp_apply Hcall using [HP] as v HP
  wp_apply (release a (payload P e)) using [Ht HP] as z Hz
  iexact Hz

theorem parallel (P : PropH) (e : Expr) (a : Val)
    (code : p.code tag a .unit = some (spin tag a)) :
    closed (world p.code) => isLock a (payload P e) ⊢ WP (race tag a e) { ⌜True⌝ } := by
  wp_closed
  unfold race
  iintro #HL
  ihave Hchild := invoke P e a code $$ [$HL]
  wp_fork Hchild
  wp_apply (invoke P e a code) using [] as v _
  ipureintro
  trivial

theorem callback (d x : Val)
    (code : ∀ t, p.code copyTag .unit t = some (Copy.implementation copyTag .unit t)) :
    closed (world p.code) => d ↦ x ⊢ WP (copyInPlace copyTag d) { d ↦ x } := by
  wp_closed
  unfold copyInPlace
  iintro Hd
  wp_load Hd
  wp_apply (Copy.spec code (d ↦ x) x) using [Hd] as y ⟨%hy,Hd⟩
  subst y
  wp_store Hd
  iexact Hd

theorem run (x : Val)
    (acq : ∀ a, p.code tag a .unit = some (spin tag a))
    (copy : ∀ t, p.code copyTag .unit t = some (Copy.implementation copyTag .unit t)) :
    closed (world p.code) => emp ⊢ WP (program tag copyTag x) { ⌜True⌝ } := by
  wp_closed
  unfold program
  iintro _
  wp_alloc a as Ha
  wp_alloc d as Hd
  have pack : d ↦ x ⊢ payload (d ↦ x) (copyInPlace copyTag d) := by
    iintro H
    iunfold payload
    iframe
    imodintro
    iintro Hd
    iapply (callback d x copy)
    iexact Hd
  ihave Hpayload := pack $$ Hd
  imod (make a (payload (d ↦ x) (copyInPlace copyTag d))) $$ [Ha Hpayload] with HL
  · iframe
  iapply (parallel _ _ _ (acq a))
  iexact HL

end Noel.HeapLang.Lock
