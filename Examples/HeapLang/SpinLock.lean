import Noel.HeapLang

/-! A dynamically allocated spin lock. The holder's ticket is two thirds
of the held lock word itself. A failed CAS needs only the remaining third. -/
namespace Noel.HeapLang.SpinLock
open Jingle.BI Jingle.Std Carol
open scoped Carol.Local

def ns : Namespace := nroot.@(10 : Nat)

def spin (tag : Nat) (a : Val) : Expr :=
  .seq (.cas a 0 1) fun seen =>
    if seen = 0 then .ret .unit else .call (.closure tag a) .unit

variable [m : Model]

abbrev locked (a : Val) : PropH := a ↦{2/3} 1
abbrev held (a : Val) : PropH := a ↦{1/3} 1
abbrev body (a : Val) (P : PropH) : PropH := (a ↦ 0 ∗ P) ∨ held a
abbrev isLock (a : Val) (P : PropH) : PropH := inv ns (body a P)
abbrev acquired (a : Val) (P : PropH) (r : Val) : PropH :=
  if r = 0 then locked a ∗ P else emp

variable (a : Val) (P : PropH)

theorem make [Storable P P] :
    a ↦ 0 ∗ P ⊢ |={⊤}=> isLock a P := by
  apply inv_alloc_from
  iintro H
  ileft
  iexact H

private theorem ticket : (a ↦ 1 : PropH) = (held a ∗ locked a) := by
  have third : (0 : Rat) < 1/3 := by grind
  have rest : (0 : Rat) < 2/3 := by grind
  have h := pointsTo_split a third rest 1
  rw [show (1/3 : Rat) + 2/3 = 1 by grind] at h
  exact h

private theorem split : a ↦ 1 ⊢ held a ∗ locked a := BI.entails_of_eq (ticket a)
private theorem join : held a ∗ locked a ⊢ a ↦ 1 := BI.entails_of_eq (ticket a).symm

theorem exclusive : locked a ∗ locked a ⊢ ⌜False⌝ := by
  iintro ⟨H1,H2⟩
  ihave %bad := pointsTo_agree a (2/3) (2/3) 1 1 $$ [$H1 $H2]
  exact False.elim ((show ¬ ((2/3 : Rat) + 2/3 ≤ 1) by grind) bad.2)

variable [p : Program]

theorem tryAcquire :
    closed (world p.code) => isLock a P ⊢
      TWP (Expr.cas a 0 1) { r => acquired a P r } := by
  wp_closed
  iintro #HL
  iinv HL with (⟨Ha,HP⟩ | Ha)
  · wp_cas Ha
    isimp only [ite_true] at Ha
    ihave ⟨Hi,Ht⟩ := split a $$ [$Ha]
    isimp only [acquired, ite_true]
    isplitl [Hi]
    · iright
      iexact Hi
    iframe
  · have ne : (1 : Val) ≠ 0 := by decide
    wp_cas_fail Ha with ne
    isimp only [acquired, ite_eq_right ne]
    isplitr []
    · iright
      iexact Ha
    iempintro

theorem spinBody [LogicFor (world p.code)] (tag : Nat) :
    (□ { isLock a P } (Expr.call (.closure tag a) .unit) { locked a ∗ P }) ∗ isLock a P ⊢
      WP (spin tag a) { locked a ∗ P } := by
  unfold spin
  iintro ⟨#IH,#HL⟩
  wp_apply (tryAcquire a P) using [] as r Hr
  by_cases h : r = 0
  · rw [ite_eq_left h]
    wp_ret
    isimp only [acquired, ite_eq_left h] at Hr
    iexact Hr
  · rw [ite_eq_right h]
    iapply IH
    iframe #

theorem acquire {tag : Nat} (code : p.code tag a .unit = some (spin tag a)) :
    closed (world p.code) => isLock a P ⊢
      WP (Expr.call (.closure tag a) .unit) { locked a ∗ P } :=
  loop_spec (world p.code) ⊤ (.call (.closure tag a) .unit) (spin tag a) (isLock a P)
    (fun _ => locked a ∗ P) (entry code) (fun [_] => spinBody a P tag)

theorem release :
    closed (world p.code) => isLock a P ∗ locked a ∗ P ⊢ TWP (Expr.store a 0) { emp } := by
  wp_closed
  iintro ⟨#HL,Ht,HP⟩
  iinv HL with (⟨Ha,_⟩ | Ha)
  · ihave %bad := pointsTo_agree a 1 (2/3) 0 1 $$ [$Ha $Ht]
    exact False.elim ((show (0 : Val) ≠ 1 by decide) bad.1)
  · ihave H := join a $$ [$Ha $Ht]
    wp_store H
    isplitr []
    · ileft
      iframe
    iempintro

end Noel.HeapLang.SpinLock
