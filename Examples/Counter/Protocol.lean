import Examples.Counter.Retry
import Examples.Shared.Machine

/-! Two workers have one exclusive contribution each. The invariant relates
their authoritative contributions to the physical word. -/
namespace Noel.Shared.Counter
open Cell Iris.Std Iris.BI Noel.Carol

def ns : Namespace := nroot.@(30 : Nat)

abbrev bits (a b : Nat) : PropS :=
  iprop(V.own (auth (.worker false) a) ∗ V.own (auth (.worker true) b))

abbrev row : PropS :=
  iprop(∃ a b : Nat, ⌜a ≤ 1 ∧ b ≤ 1⌝ ∗ pt (a+b) ∗ bits a b)

abbrev shared : PropS := iprop(□ V.inv ns row)
abbrev ticket (i : Bool) : PropS := V.own (frag (.worker i) 0)
abbrev receipt (i : Bool) : PropS := V.own (frag (.worker i) 1)
abbrev ready (i : Bool) : PropS := iprop(shared ∗ ticket i)
abbrev done (i : Bool) (v : Nat) : PropS := iprop(⌜1 ≤ v ∧ v ≤ 2⌝ ∗ receipt i)

variable {ρ : Code} {tag : Nat}

theorem make : pt 0 ∗ bits 0 0 ⊢ |={⊤}=> shared := by
  have pack : pt 0 ∗ bits 0 0 ⊢ row := by
    iintro ⟨Hp,Hb⟩
    iexists 0, 0
    iframe
    ipureintro
    decide
  exact Complete.trans pack (S.share (Vault.store_valid User) ⊤ ns row)

/-- A worker that still owns the zero fragment cannot already have
contributed. Change that coordinate alone, together with its fragment. -/
theorem mark (i : Bool) (a b : Nat) (h : a ≤ 1 ∧ b ≤ 1) (E : CoPset) :
    bits a b ∗ ticket i ⊢ |={E}=> ∃ x y : Nat,
      ⌜x ≤ 1 ∧ y ≤ 1 ∧ x+y = a+b+1 ∧ a+b+1 ≤ 2 ∧
        (if i then x = a ∧ y = 1 else x = 1 ∧ y = b)⌝ ∗ bits x y ∗ receipt i := by
  sorry -- GAP K1

theorem readRow (E : CoPset) :
    row ∗ emp ⊢ WP[world ρ,E] Expr.load {{ _, row ∗ emp }} := by
  iintro ⟨⟨%a,%b,%h,Hp,Hb⟩,_⟩
  wp_apply (read (a+b)) using [Hp] as v ⟨_,Hp⟩
  isplitr []
  · iexists a, b
    iframe
    ipureintro
    exact h
  iempintro

theorem snapshot (i : Bool) : ready i ⊢ WP[world ρ] Expr.load {{ _, ready i }} := by
  have load : shared ⊢ WP[world ρ] Expr.load {{ _, emp }} := by
    iintro #Hs
    iapply (S.atomicInv (world ρ) (Vault.store_valid User) CoPset.subseteq_top
      row loadAtomic iprop(emp) (fun _ => iprop(emp)) (readRow _))
    iframe #
    all_goals iempintro
  iintro ⟨#Hs,Ht⟩
  wp_apply load using [] as v _
  iunfold ready
  iframe ∗ #

abbrev exchange (i : Bool) (n seen : Nat) : PropS :=
  if seen = n then done i (n + 1) else ticket i

/-- Compare against the value observed inside this opening. An earlier
snapshot may be stale. Only the equal branch spends the ticket. -/
theorem casRow (E : CoPset) (i : Bool) (n : Nat) :
    row ∗ ticket i ⊢
      WP[world ρ,E] (Expr.cas n (n + 1)) {{ seen, row ∗ exchange i n seen }} := by
  iintro ⟨⟨%a,%b,%h,Hp,Hb⟩,Ht⟩
  by_cases he : a + b = n
  · subst n
    iapply fupd_wp
    imod (mark i a b h E) $$ [Hb Ht] with ⟨%x,%y,%facts,Hb,Hr⟩
    · iframe
    imodintro
    wp_apply (cas (a+b) (a+b) (a+b+1)) using [Hp] as v ⟨%hv,Hp⟩
    subst v
    isimp only [ite_true, if_pos (rfl : a+b = a+b)] at Hp
    isimp only [exchange, ite_true, if_pos (rfl : a+b = a+b)]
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
    isimp only [if_neg he] at Hp
    isimp only [exchange, if_neg he]
    isplitl [Hp Hb]
    · iexists a, b
      iframe
      ipureintro
      exact h
    iexact Ht

theorem attempt (i : Bool) (n : Nat) :
    ready i ⊢ WP[world ρ] (Expr.cas n (n + 1)) {{ outcome (ready i) (done i) n }} := by
  have step : V.inv ns row ∗ ticket i ⊢ WP[world ρ] (Expr.cas n (n + 1)) {{ exchange i n }} :=
    S.atomicInv (world ρ) (Vault.store_valid User) CoPset.subseteq_top row
      (casAtomic n (n+1)) (ticket i) (exchange i n) (casRow _ i n)
  iintro ⟨#Hs,Ht⟩
  wp_apply step using [Ht] as v H
  by_cases he : v = n
  · isimp only [outcome, if_pos he]
    isimp only [exchange, if_pos he] at H
    iexact H
  · isimp only [outcome, if_neg he, ready]
    isimp only [exchange, if_neg he] at H
    iframe ∗ #

theorem worker (i : Bool) (code : ρ tag 0 = some (loop tag)) :
    shared ∗ ticket i ⊢ WP[world ρ] (Expr.call tag 0) {{ done i }} :=
  increment (R := ready i) ⟨snapshot i,attempt i⟩ code

end Noel.Shared.Counter
