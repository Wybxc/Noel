import Examples.Counter.Retry
import Examples.Shared.Machine

/-! Two workers have one exclusive contribution each. The invariant relates
their authoritative contributions to the physical word. -/
namespace Noel.Shared.Counter
open Cell Iris.Std Iris.BI Noel.Carol
open scoped Noel.Logic Noel.Carol.Local

def ns : Namespace := nroot.@(30 : Nat)

abbrev bits (a b : Nat) : PropS :=
  V.own (auth (.worker false) a) ∗ V.own (auth (.worker true) b)

abbrev row : PropS :=
  ∃ a b : Nat, ⌜a ≤ 1 ∧ b ≤ 1⌝ ∗ pt (a+b) ∗ bits a b

abbrev shared : PropS := □ V.inv ns row
abbrev ticket (i : Bool) : PropS := V.own (frag (.worker i) 0)
abbrev receipt (i : Bool) : PropS := V.own (frag (.worker i) 1)
abbrev ready (i : Bool) : PropS := shared ∗ ticket i
abbrev done (i : Bool) (v : Nat) : PropS := ⌜1 ≤ v ∧ v ≤ 2⌝ ∗ receipt i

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
  let cur : Nat := if i then b else a
  have hZero : bits a b ∗ₙ ticket i ⊢ₙ Connectives.pure (cur = 0) := by
    dsimp [cur]
    cases i
    · have h1 := own_auth_frag_eq_at (.worker false) a 0
      have hEq : (bits a b ∗ₙ ticket false) =
          ((V.own (auth (.worker false) a) ∗ₙ V.own (frag (.worker false) 0)) ∗ₙ
            V.own (auth (.worker true) b)) := by
        unfold bits ticket
        change ((V.own (auth (.worker false) a) ∗ₙ V.own (auth (.worker true) b)) ∗ₙ
            V.own (frag (.worker false) 0)) =
          ((V.own (auth (.worker false) a) ∗ₙ V.own (frag (.worker false) 0)) ∗ₙ
            V.own (auth (.worker true) b))
        ac_rfl
      refine Complete.trans (BI.entails_of_eq hEq) ?_
      refine Complete.trans (BI.sep_left h1) ?_
      exact BI.sep_left_affine _ _
    · have h1 := own_auth_frag_eq_at (.worker true) b 0
      have hEq : (bits a b ∗ₙ ticket true) =
          ((V.own (auth (.worker true) b) ∗ₙ V.own (frag (.worker true) 0)) ∗ₙ
            V.own (auth (.worker false) a)) := by
        unfold bits ticket
        change ((V.own (auth (.worker false) a) ∗ₙ V.own (auth (.worker true) b)) ∗ₙ
            V.own (frag (.worker true) 0)) =
          ((V.own (auth (.worker true) b) ∗ₙ V.own (frag (.worker true) 0)) ∗ₙ
            V.own (auth (.worker false) a))
        ac_rfl
      refine Complete.trans (BI.entails_of_eq hEq) ?_
      refine Complete.trans (BI.sep_left h1) ?_
      exact BI.sep_left_affine _ _
  refine pure_uses hZero ?_
  intro hcur
  cases i
  · have ha0 : a = 0 := by simpa [cur] using hcur
    let u : User := RA.op (RA.op (auth (.worker false) a) (auth (.worker true) b))
      (frag (.worker false) 0)
    let v : User := RA.op (RA.op (auth (.worker false) 1) (auth (.worker true) b))
      (frag (.worker false) 1)
    have hAuthValid : RA.valid (RA.op (auth (.worker false) a) (auth (.worker true) b)) :=
      valid_op_disjoint (by decide) a b
    have hAuthValid' : RA.valid (RA.op (auth (.worker false) 1) (auth (.worker true) b)) :=
      valid_op_disjoint (by decide) 1 b
    have hSrc : (bits a b ∗ₙ ticket false) = V.own u := by
      unfold bits ticket u
      change ((V.own (auth (.worker false) a) ∗ₙ V.own (auth (.worker true) b)) ∗ₙ
          V.own (frag (.worker false) 0)) =
        V.own (RA.op (RA.op (auth (.worker false) a) (auth (.worker true) b))
          (frag (.worker false) 0))
      rw [own_user_sep (valid_auth _ _) (valid_auth _ _),
        own_user_sep hAuthValid (valid_frag _ _)]
    have hDstSplit : V.own v = (bits 1 b ∗ₙ receipt false) := by
      unfold bits receipt v
      change V.own (RA.op (RA.op (auth (.worker false) 1) (auth (.worker true) b))
          (frag (.worker false) 1)) =
        ((V.own (auth (.worker false) 1) ∗ₙ V.own (auth (.worker true) b)) ∗ₙ
          V.own (frag (.worker false) 1))
      rw [own_user_sep (valid_auth _ _) (valid_auth _ _),
        own_user_sep hAuthValid' (valid_frag _ _)]
    have hOwnUpd : Assertion.own (userRes u) ⊢ₙ
        BasicUpdate.upd (Assertion.own (userRes v)) := by
      refine own_slot_update (u := u) (v := v) (sl := .worker false)
        (a := a) (b := 0) (m' := ⟨.one 1, .one 1⟩) ?_ ?_ ?_ (valid_full_slot 1)
      · dsimp only [u]
        rw [user_op_at, user_op_at]
        rw [show (auth (.worker false) a) (.worker false) = ⟨.one a, .unit⟩ by
              simp [auth, single],
            show (auth (.worker true) b) (.worker false) = RA.unit by
              simp [auth, single],
            show (frag (.worker false) 0) (.worker false) = ⟨.unit, .one 0⟩ by
              simp [frag, single]]
        rfl
      · intro j hj
        change (RA.op (RA.op (auth (.worker false) 1) (auth (.worker true) b))
            (frag (.worker false) 1) j) =
          (RA.op (RA.op (auth (.worker false) a) (auth (.worker true) b))
            (frag (.worker false) 0) j)
        simp only [user_op_at]
        have hA1 : (auth (.worker false) 1) j = RA.unit := by
          simp [auth, single, hj]
        have hA0 : (auth (.worker false) a) j = RA.unit := by
          simp [auth, single, hj]
        have hF1 : (frag (.worker false) 1) j = RA.unit := by
          simp [frag, single, hj]
        have hF0 : (frag (.worker false) 0) j = RA.unit := by
          simp [frag, single, hj]
        rw [hA1, hA0, hF1, hF0]
      · dsimp only [v]
        rw [user_op_at, user_op_at]
        rw [show (auth (.worker false) 1) (.worker false) = ⟨.one 1, .unit⟩ by
              simp [auth, single],
            show (auth (.worker true) b) (.worker false) = RA.unit by
              simp [auth, single],
            show (frag (.worker false) 1) (.worker false) = ⟨.unit, .one 1⟩ by
              simp [frag, single]]
        rfl
    let facts : Prop :=
      1 ≤ 1 ∧ b ≤ 1 ∧ 1 + b = a + b + 1 ∧ a + b + 1 ≤ 2 ∧
        (if false then (1 = a ∧ b = 1) else (1 = 1 ∧ b = b))
    have hfacts : facts := by
      refine ⟨Nat.le_refl 1, h.2, ?_, ?_, ?_⟩
      · omega
      · omega
      · simp
    have hDst : Assertion.own (userRes v) ⊢ₙ
        someOf fun x : Nat => someOf fun y : Nat =>
          Connectives.pure
            (x ≤ 1 ∧ y ≤ 1 ∧ x+y = a+b+1 ∧ a+b+1 ≤ 2 ∧
              (if false then x = a ∧ y = 1 else x = 1 ∧ y = b)) ∗ₙ
            bits x y ∗ₙ receipt false := by
      refine BI.witness 1 ?_
      refine BI.witness b ?_
      refine Complete.trans ?_ (insert_pure hfacts _)
      exact BI.entails_of_eq hDstSplit
    have hUpd : bits a b ∗ₙ ticket false ⊢ₙ
        BasicUpdate.upd (someOf fun x : Nat => someOf fun y : Nat =>
          Connectives.pure
            (x ≤ 1 ∧ y ≤ 1 ∧ x+y = a+b+1 ∧ a+b+1 ≤ 2 ∧
              (if false then x = a ∧ y = 1 else x = 1 ∧ y = b)) ∗ₙ
            bits x y ∗ₙ receipt false) := by
      refine Complete.trans (BI.entails_of_eq hSrc) ?_
      exact Complete.trans hOwnUpd (BasicUpdate.mono hDst)
    exact Complete.trans hUpd basic_to_shift
  · have hb0 : b = 0 := by simpa [cur] using hcur
    let u : User := RA.op (RA.op (auth (.worker false) a) (auth (.worker true) b))
      (frag (.worker true) 0)
    let v : User := RA.op (RA.op (auth (.worker false) a) (auth (.worker true) 1))
      (frag (.worker true) 1)
    have hAuthValid : RA.valid (RA.op (auth (.worker false) a) (auth (.worker true) b)) :=
      valid_op_disjoint (by decide) a b
    have hAuthValid' : RA.valid (RA.op (auth (.worker false) a) (auth (.worker true) 1)) :=
      valid_op_disjoint (by decide) a 1
    have hSrc : (bits a b ∗ₙ ticket true) = V.own u := by
      unfold bits ticket u
      change ((V.own (auth (.worker false) a) ∗ₙ V.own (auth (.worker true) b)) ∗ₙ
          V.own (frag (.worker true) 0)) =
        V.own (RA.op (RA.op (auth (.worker false) a) (auth (.worker true) b))
          (frag (.worker true) 0))
      rw [own_user_sep (valid_auth _ _) (valid_auth _ _),
        own_user_sep hAuthValid (valid_frag _ _)]
    have hDstSplit : V.own v = (bits a 1 ∗ₙ receipt true) := by
      unfold bits receipt v
      change V.own (RA.op (RA.op (auth (.worker false) a) (auth (.worker true) 1))
          (frag (.worker true) 1)) =
        ((V.own (auth (.worker false) a) ∗ₙ V.own (auth (.worker true) 1)) ∗ₙ
          V.own (frag (.worker true) 1))
      rw [own_user_sep (valid_auth _ _) (valid_auth _ _),
        own_user_sep hAuthValid' (valid_frag _ _)]
    have hOwnUpd : Assertion.own (userRes u) ⊢ₙ
        BasicUpdate.upd (Assertion.own (userRes v)) := by
      refine own_slot_update (u := u) (v := v) (sl := .worker true)
        (a := b) (b := 0) (m' := ⟨.one 1, .one 1⟩) ?_ ?_ ?_ (valid_full_slot 1)
      · dsimp only [u]
        rw [user_op_at, user_op_at]
        rw [show (auth (.worker false) a) (.worker true) = RA.unit by
              simp [auth, single],
            show (auth (.worker true) b) (.worker true) = ⟨.one b, .unit⟩ by
              simp [auth, single],
            show (frag (.worker true) 0) (.worker true) = ⟨.unit, .one 0⟩ by
              simp [frag, single]]
        rfl
      · intro j hj
        change (RA.op (RA.op (auth (.worker false) a) (auth (.worker true) 1))
            (frag (.worker true) 1) j) =
          (RA.op (RA.op (auth (.worker false) a) (auth (.worker true) b))
            (frag (.worker true) 0) j)
        simp only [user_op_at]
        have hA1 : (auth (.worker true) 1) j = RA.unit := by
          simp [auth, single, hj]
        have hA0 : (auth (.worker true) b) j = RA.unit := by
          simp [auth, single, hj]
        have hF1 : (frag (.worker true) 1) j = RA.unit := by
          simp [frag, single, hj]
        have hF0 : (frag (.worker true) 0) j = RA.unit := by
          simp [frag, single, hj]
        rw [hA1, hA0, hF1, hF0]
      · dsimp only [v]
        rw [user_op_at, user_op_at]
        rw [show (auth (.worker false) a) (.worker true) = RA.unit by
              simp [auth, single],
            show (auth (.worker true) 1) (.worker true) = ⟨.one 1, .unit⟩ by
              simp [auth, single],
            show (frag (.worker true) 1) (.worker true) = ⟨.unit, .one 1⟩ by
              simp [frag, single]]
        rfl
    let facts : Prop :=
      a ≤ 1 ∧ 1 ≤ 1 ∧ a + 1 = a + b + 1 ∧ a + b + 1 ≤ 2 ∧
        (if true then (a = a ∧ 1 = 1) else (a = 1 ∧ 1 = b))
    have hfacts : facts := by
      refine ⟨h.1, Nat.le_refl 1, ?_, ?_, ?_⟩
      · omega
      · omega
      · simp
    have hDst : Assertion.own (userRes v) ⊢ₙ
        someOf fun x : Nat => someOf fun y : Nat =>
          Connectives.pure
            (x ≤ 1 ∧ y ≤ 1 ∧ x+y = a+b+1 ∧ a+b+1 ≤ 2 ∧
              (if true then x = a ∧ y = 1 else x = 1 ∧ y = b)) ∗ₙ
            bits x y ∗ₙ receipt true := by
      refine BI.witness a ?_
      refine BI.witness 1 ?_
      refine Complete.trans ?_ (insert_pure hfacts _)
      exact BI.entails_of_eq hDstSplit
    have hUpd : bits a b ∗ₙ ticket true ⊢ₙ
        BasicUpdate.upd (someOf fun x : Nat => someOf fun y : Nat =>
          Connectives.pure
            (x ≤ 1 ∧ y ≤ 1 ∧ x+y = a+b+1 ∧ a+b+1 ≤ 2 ∧
              (if true then x = a ∧ y = 1 else x = 1 ∧ y = b)) ∗ₙ
            bits x y ∗ₙ receipt true) := by
      refine Complete.trans (BI.entails_of_eq hSrc) ?_
      exact Complete.trans hOwnUpd (BasicUpdate.mono hDst)
    exact Complete.trans hUpd basic_to_shift

variable [p : Program] {tag : Nat}

theorem readRow (E : CoPset) :
    row ∗ emp ⊢ WP Expr.load @ E { row ∗ emp } := by
  iintro ⟨⟨%a,%b,%h,Hp,Hb⟩,_⟩
  wp_apply (read (a+b)) using [Hp] as v ⟨_,Hp⟩
  isplitr []
  · iexists a, b
    iframe
    ipureintro
    exact h
  iempintro

theorem snapshot (i : Bool) : ready i ⊢ WP Expr.load { ready i } := by
  have load : shared ⊢ WP Expr.load { emp } := by
    iintro #Hs
    iapply (S.atomicInv (world p.code) (Vault.store_valid User) CoPset.subseteq_top
      row loadAtomic emp (fun _ => emp) (readRow _))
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
      WP (Expr.cas n (n + 1)) @ E { seen => row ∗ exchange i n seen } := by
  iintro ⟨⟨%a,%b,%h,Hp,Hb⟩,Ht⟩
  by_cases he : a + b = n
  · subst n
    iapply fupd_wp
    imod (mark i a b h E) $$ [Hb Ht] with ⟨%x,%y,%facts,Hb,Hr⟩
    · iframe
    imodintro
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
  have step : V.inv ns row ∗ ticket i ⊢ WP (Expr.cas n (n + 1)) { v => exchange i n v } :=
    S.atomicInv (world p.code) (Vault.store_valid User) CoPset.subseteq_top row
      (casAtomic n (n+1)) (ticket i) (exchange i n) (casRow _ i n)
  iintro ⟨#Hs,Ht⟩
  wp_apply step using [Ht] as v H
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
