import Noel.HeapLang.Tactics
import Noel.Program.Atomic

/-! A verified read/compute/CAS loop. An operation computes a replacement
and a return value. The closure environment can carry both the
address being modified and extra arguments for the operation. -/
namespace Noel.HeapLang.Modify
open Jingle.BI Jingle.Std Carol
open scoped Carol.Local

def call (tag : Nat) (env : Val) : Expr := .call (.closure tag env) .unit

def body (tag : Nat) (env a : Val) (op : Val → Val × Val) : Expr :=
  .seq (.load a) fun old =>
  .seq (.cas a old (op old).1) fun seen =>
    if seen = old then .ret (op old).2 else call tag env

variable [m : Model] {X : Type} (a : Val) (E F : CoPset)
variable (encode : X → Val) (next : X → X) (out : X → Val) (Q : Val → PropH)

/-- Each attempt can encounter a different abstract state. -/
abbrev pending : PropH :=
  Atomic.update E F (fun x => a ↦ encode x) (fun x (_ : Unit) => a ↦ encode (next x))
    (fun x _ => Q (out x))

variable [p : Program]

/-- A read aborts the opening unconditionally. It makes no promise that
the observed value survives until the compare-exchange. -/
theorem sample :
    closed (world p.code) => pending a E F encode next out Q ⊢
      TWP (Expr.load a) @ E { pending a E F encode next out Q } := by
  wp_closed
  iintro H
  imod H with ⟨%x,Ha,Hclose⟩
  icases Hclose with ⟨Habort,-⟩
  wp_load Ha
  iapply Habort
  iexact Ha

variable (op : Val → Val × Val)
variable (implements : ∀ x, op (encode x) = (encode (next x), out x))
include implements

theorem attempt (old : Val) :
    closed (world p.code) => pending a E F encode next out Q ⊢
      TWP (Expr.cas a old (op old).1) @ E
        { seen => if seen = old then Q (op old).2 else pending a E F encode next out Q } := by
  wp_closed
  iintro H
  imod H with ⟨%x,Ha,Hclose⟩
  by_cases eq : encode x = old
  · subst old
    icases Hclose with ⟨-,Hcommit⟩
    wp_cas Ha
    isimp only [ite_true, implements] at Ha
    isimp only [ite_true, implements]
    iapply Hcommit $$ %()
    iexact Ha
  · icases Hclose with ⟨Habort,-⟩
    wp_cas_fail Ha with eq
    isimp only [ite_eq_right eq]
    iapply Habort
    iexact Ha

theorem checkBody [LogicFor (world p.code)] (tag : Nat) (env : Val) :
    ({ pending a E F encode next out Q } (call tag env) @ E { v => Q v }) ∗
      pending a E F encode next out Q ⊢ WP (body tag env a op) @ E { v => Q v } := by
  unfold body
  iintro ⟨#IH,H⟩
  wp_apply (sample a E F encode next out Q) using [H] as old H
  wp_apply (attempt a E F encode next out Q op implements old) using [H] as seen H
  by_cases eq : seen = old
  · isimp only [ite_eq_left eq] at H
    rw [ite_eq_left eq]
    wp_ret
    iexact H
  · isimp only [ite_eq_right eq] at H
    rw [ite_eq_right eq]
    iapply IH
    iexact H

/-- A multi-step operation with a single abstract state change. The
physical call entry validates each retry through Canon. -/
theorem atomic {tag : Nat} {env : Val} (code : p.code tag env .unit = some (body tag env a op)) :
    ⊢ Atomic.Triple (world p.code) E F (call tag env)
      (fun x => a ↦ encode x) (fun x (_ : Unit) => a ↦ encode (next x)) (fun x _ => out x) := by
  apply Atomic.Triple.valid_iff.mpr
  intro post
  exact loop_spec (world p.code) E (call tag env) (body tag env a op)
    (pending a E F encode next out post) post (entry code)
    (fun [_] => checkBody a E F encode next out post op implements tag env)

/-- Keep E private to the implementation throughout the client protocol. -/
theorem atomicSingle {tag : Nat} {env : Val}
    (code : p.code tag env .unit = some (body tag env a op)) :
    closed (world p.code) =>
      ⊢ ATOMIC ⟨ x => a ↦ encode x ⟩ (call tag env) @ E
        ⟨ a ↦ encode (next x) | out x ⟩ :=
  Complete.trans (atomic a ⊤ E encode next out op implements code) (Atomic.Triple.reserve E)

end Noel.HeapLang.Modify
