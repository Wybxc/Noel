import Examples.Counter.Retry
import Examples.Shared.Machine

/-! Two workers have one exclusive contribution each. The invariant relates
their authoritative contributions to the physical word. -/
namespace Noel.Shared.Counter
open Cell Ghost Iris.Std Iris.BI Noel.Carol
open scoped Noel.Logic Noel.Carol.Local

def ns : Namespace := nroot.@(30 : Nat)

inductive Contribution
def workerName (i : Bool) : Name Contribution := ⟨if i then 1 else 0⟩

variable [m : Model] [InG resources Contribution Memory]

abbrev part (i : Bool) (n : Nat) : PropS := own (workerName i) (Memory.owner n)
abbrev bits (a b : Nat) : PropS := part false a ∗ part true b

abbrev row : PropS :=
  ∃ a b : Nat, ⌜a ≤ 1 ∧ b ≤ 1⌝ ∗ pt (a+b) ∗ bits a b

abbrev shared : PropS := inv ns row
abbrev ticket (i : Bool) : PropS := own (workerName i) (Memory.fragment 0)
abbrev receipt (i : Bool) : PropS := own (workerName i) (Memory.fragment 1)
abbrev ready (i : Bool) : PropS := shared ∗ ticket i
abbrev done (i : Bool) (v : Nat) : PropS := ⌜1 ≤ v ∧ v ≤ 2⌝ ∗ receipt i

theorem make : pt 0 ∗ bits 0 0 ⊢ |={⊤}=> shared := by
  have pack : pt 0 ∗ bits 0 0 ⊢ row := by
    iintro ⟨Hp,Hb⟩
    iexists 0, 0
    iframe
    ipureintro
    decide
  exact Complete.trans pack (inv_alloc ⊤ ns row)

theorem spend (i : Bool) (n : Nat) (E : CoPset) :
    part i n ∗ ticket i ⊢ |={E}=> ⌜n = 0⌝ ∗ part i 1 ∗ receipt i := by
  refine pure_uses (Memory.agree (workerName i) n 0) ?_
  intro h
  subst n
  refine Complete.trans (Memory.replace (workerName i) 0 1) ?_
  refine Complete.trans basic_to_shift (MaskedUpdate.mono ?_)
  exact Complete.trans Noel.BI.emp_sep.mpr (Noel.BI.sep_left (Noel.BI.pure_intro rfl))

/-- A worker that still owns the zero fragment cannot already have
contributed. Change that coordinate alone, together with its fragment. -/
theorem mark (i : Bool) (a b : Nat) (h : a ≤ 1 ∧ b ≤ 1) (E : CoPset) :
    bits a b ∗ ticket i ⊢ |={E}=> ∃ x y : Nat,
      ⌜x ≤ 1 ∧ y ≤ 1 ∧ x+y = a+b+1 ∧ a+b+1 ≤ 2 ∧
        (if i then x = a ∧ y = 1 else x = 1 ∧ y = b)⌝ ∗ bits x y ∗ receipt i := by
  iintro ⟨⟨Ha,Hb⟩,Ht⟩
  cases i
  · imod (spend false a E) $$ [Ha Ht] with ⟨%ha,Ha,Hr⟩
    · iframe
    imodintro
    iexists 1,b
    iunfold bits
    iframe
    ipureintro
    exact ⟨Nat.le_refl _,h.2,by omega,by omega,rfl,rfl⟩
  · imod (spend true b E) $$ [Hb Ht] with ⟨%hb,Hb,Hr⟩
    · iframe
    imodintro
    iexists a,1
    iunfold bits
    iframe
    ipureintro
    exact ⟨h.1,Nat.le_refl _,by omega,by omega,rfl,rfl⟩

variable [p : Program] {tag : Nat}

closed (world p.code) where
  theorem snapshot (i : Bool) : ready i ⊢ WP Expr.load { ready i } := by
    iintro ⟨#Hs,Ht⟩
    iinv Hs with ⟨%a,%b,%h,Hp,Hb⟩ Hclose
    wp_apply (read (a+b)) using [Hp] as v ⟨_,Hp⟩
    imod Hclose $$ [Hp Hb] with _
    · iexists a, b
      iframe
      ipureintro
      exact h
    imodintro
    iunfold ready
    iframe ∗ #

abbrev exchange (i : Bool) (n seen : Nat) : PropS :=
  if seen = n then done i (n + 1) else ticket i

closed (world p.code) where
  /-- Compare against the value observed inside this opening. An earlier
  snapshot may be stale. Only the equal branch spends the ticket. -/
  theorem casRow (E : CoPset) (i : Bool) (n : Nat) :
      row ∗ ticket i ⊢
        WP (Expr.cas n (n + 1)) @ E { seen => row ∗ exchange i n seen } := by
    iintro ⟨⟨%a,%b,%h,Hp,Hb⟩,Ht⟩
    by_cases he : a + b = n
    · subst n
      imod (mark i a b h E) $$ [Hb Ht] with ⟨%x,%y,%facts,Hb,Hr⟩
      · iframe
      wp_apply (cas (a+b) (a+b) (a+b+1)) using [Hp] as v ⟨%hv,Hp⟩
      subst v
      isimp only [ite_true, ite_eq_left (rfl : a+b = a+b)] at Hp
      isimp only [exchange, ite_true, ite_eq_left (rfl : a+b = a+b)]
      obtain ⟨hx,hy,sum,upper,_⟩ := facts
      isplitl [Hp Hb]
      · iexists x, y
        rw [sum]
        iframe
        ipureintro
        exact ⟨hx,hy⟩
      iunfold done
      iframe
      ipureintro
      exact ⟨Nat.succ_pos _,upper⟩
    · wp_apply (cas (a+b) n (n+1)) using [Hp] as v ⟨%hv,Hp⟩
      subst v
      isimp only [ite_eq_right he] at Hp
      isimp only [exchange, ite_eq_right he]
      isplitl [Hp Hb]
      · iexists a, b
        iframe
        ipureintro
        exact h
      iexact Ht

  theorem attempt (i : Bool) (n : Nat) :
      ready i ⊢ WP (Expr.cas n (n + 1)) { v => outcome (ready i) (done i) n v } := by
    iintro ⟨#Hs,Ht⟩
    iinv Hs with Hr
    wp_apply (casRow _ i n) using [Hr Ht] as v ⟨Hr,H⟩
    isplitl [Hr]
    · iexact Hr
    by_cases he : v = n
    · isimp only [outcome, ite_eq_left he]
      isimp only [exchange, ite_eq_left he] at H
      iexact H
    · isimp only [outcome, ite_eq_right he, ready]
      isimp only [exchange, ite_eq_right he] at H
      iframe ∗ #

  theorem worker (i : Bool) (code : p.code tag 0 = some (loop tag)) :
      shared ∗ ticket i ⊢ WP (tag 0) { v => done i v } :=
    increment (R := ready i) ⟨snapshot i,attempt i⟩ code

end Noel.Shared.Counter
