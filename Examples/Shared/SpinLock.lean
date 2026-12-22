import Examples.Shared.Machine

/-! A generic spin lock over the one-word machine. Sharing chooses a payload
once. Neither acquiring nor releasing requires a representation argument. -/
namespace Noel.Shared.SpinLock
open Cell Ghost Iris.Std Iris.BI Noel.Carol Noel.Canon
open scoped Noel.Logic Noel.Carol.Local

def ns : Namespace := nroot.@(10 : Nat)
inductive Ticket
def ticketName : Name Ticket := ⟨0⟩

variable [m : Model] [tickets : InG User Ticket Memory]

abbrev locked : PropS := own ticketName (Memory.fragment 1)

def body (c : Vault.Formula User) : Vault.Formula User :=
  .disj (.sep (ptCode 0) (.sep (.own (component ticketName (Memory.fragment 1))) c)) (ptCode 1)

abbrev isLock (P : PropS) : PropS :=
  □ V.withCode P (fun c => V.token ns (body c))

variable (P : PropS)

/-- Register a preallocated free word. The unique ticket starts inside. -/
theorem make [pack : V.Storable P] :
    pt 0 ∗ locked ∗ P ⊢ |={⊤}=> isLock P := by
  have put : P ⊢ ∃ c, V.codec P c ∗ V.denote c := pack.pack
  iintro ⟨Hw,Ht,HP⟩
  icases put $$ HP with ⟨%c,Hc,Hd⟩
  have install : pt 0 ∗ locked ∗ V.denote c ⊢ |={⊤}=> □ V.token ns (body c) :=
    Complete.trans BI.or_intro_l
      (S.install (Vault.store_valid User) ⊤ ns (body c))
  imod install $$ [Hw Ht Hd] with #Hi
  · iframe
  imodintro
  icases Hc with #HC
  imodintro
  iexists c
  iframe #

abbrev acquired (seen : Nat) : PropS :=
  if seen = 0 then (locked ∗ P) else emp

omit tickets in
theorem codec_denote_elim {c : Vault.Formula User} :
    V.denote c ∗ₙ V.codec P c ⊢ₙ P := by
  let D := V.denote c
  let A : PropS := (P -∗ₙ D) ∧ₙ (D -∗ₙ P)
  change D ∗ₙ box A ⊢ₙ P
  have h1 : D ∗ₙ box A ⊢ₙ D ∗ₙ A := BI.sep_right (BI.box_elim A)
  have h2 : D ∗ₙ A ⊢ₙ D ∗ₙ (D -∗ₙ P) := BI.sep_right BI.and_elim_r
  have h3 : D ∗ₙ (D -∗ₙ P) ⊢ₙ P :=
    Complete.trans BI.sep_symm (BI.wand_elim Complete.refl)
  exact Complete.trans h1 (Complete.trans h2 h3)

omit tickets in
theorem codec_denote_intro {c : Vault.Formula User} :
    P ∗ₙ V.codec P c ⊢ₙ V.denote c := by
  let D := V.denote c
  let A : PropS := (P -∗ₙ D) ∧ₙ (D -∗ₙ P)
  change P ∗ₙ box A ⊢ₙ D
  have h1 : P ∗ₙ box A ⊢ₙ P ∗ₙ A := BI.sep_right (BI.box_elim A)
  have h2 : P ∗ₙ A ⊢ₙ P ∗ₙ (P -∗ₙ D) := BI.sep_right BI.and_elim_l
  have h3 : P ∗ₙ (P -∗ₙ D) ⊢ₙ D :=
    Complete.trans BI.sep_symm (BI.wand_elim Complete.refl)
  exact Complete.trans h1 (Complete.trans h2 h3)

theorem denote_body (c : Vault.Formula User) :
    V.denote (body c) = ((pt 0 ∗ₙ locked ∗ₙ V.denote c) ∨ₙ pt 1) := by
  rfl

variable [p : Program]

/-- Only the successful branch takes the key and decodes the contents.
The failed branch leaves the entire invariant in place. -/
theorem takeStep (c : Vault.Formula User) (E : CoPset)
    (yes : pt 0 ⊢ WP (Expr.cas 0 1) @ E { r => ⌜r = 0⌝ ∗ pt 1 })
    (no : pt 1 ⊢ WP (Expr.cas 0 1) @ E { r => ⌜r = 1⌝ ∗ pt 1 }) :
    V.denote (body c) ∗ V.codec P c ⊢
      WP (Expr.cas 0 1) @ E { r => V.denote (body c) ∗ acquired P r } := by
  let w : World (lang p.code) PropS := world p.code
  let D := V.denote c
  let B := V.denote (body c)
  let C := V.codec P c
  let Q : Nat → PropS := fun r => B ∗ₙ acquired P r
  change B ∗ₙ C ⊢ₙ wp w E (.cas 0 1) Q
  have hBody := denote_body c
  change B = ((pt 0 ∗ₙ locked ∗ₙ D) ∨ₙ pt 1) at hBody
  have hPtB : pt 1 ⊢ₙ B := by
    rw [hBody]
    exact BI.or_intro_r
  have hLeft : (pt 0 ∗ₙ locked ∗ₙ D) ∗ₙ C ⊢ₙ wp w E (.cas 0 1) Q := by
    let R : PropS := (locked ∗ₙ D) ∗ₙ C
    have hSrc : ((pt 0 ∗ₙ locked ∗ₙ D) ∗ₙ C) = (pt 0 ∗ₙ R) := by
      dsimp [R]
      exact BI.assoc
    refine Complete.trans (BI.entails_of_eq hSrc) ?_
    refine Complete.trans (BI.sep_left yes (R := R)) ?_
    refine wp_post_frame w (R := R)
      (P := fun r => Connectives.pure (r = 0) ∗ₙ pt 1) (Q := Q) ?_
    intro r
    by_cases hr : r = 0
    · subst r
      have hpre : ((Connectives.pure (0 = 0) ∗ₙ pt 1) ∗ₙ R) = (pt 1 ∗ₙ R) := by
        rw [BI.pure_eq_emp rfl, BI.unit]
      have hRP : R ⊢ₙ (locked ∗ₙ P) := by
        refine Complete.trans (BI.entails_of_eq (BI.assoc (P := locked) (Q := D) (T := C))) ?_
        exact BI.sep_right (codec_denote_elim (P := P) (c := c))
      have hMain : pt 1 ∗ₙ R ⊢ₙ Q 0 := by
        dsimp only [Q, acquired]
        simp only [ite_true]
        exact BI.sep_mono hPtB hRP
      exact Complete.trans (BI.entails_of_eq hpre) hMain
    · have hpF : Connectives.pure (r = 0) ⊢ₙ (Connectives.pure False : PropS) :=
        BI.pure_mono (fun h => hr h)
      have h1 : (Connectives.pure (r = 0) ∗ₙ pt 1) ∗ₙ R ⊢ₙ
          (Connectives.pure False ∗ₙ pt 1) ∗ₙ R :=
        BI.sep_mono (BI.sep_mono hpF Complete.refl) Complete.refl
      have h2 : (Connectives.pure False ∗ₙ pt 1) ∗ₙ R ⊢ₙ
          (Connectives.pure False : PropS) :=
        Complete.trans (BI.sep_left_affine _ _) (BI.sep_left_affine _ _)
      exact Complete.trans (Complete.trans h1 h2) (BI.false_elim (Q r))
  have hRight : pt 1 ∗ₙ C ⊢ₙ wp w E (.cas 0 1) Q := by
    refine Complete.trans (BI.sep_left no (R := C)) ?_
    refine wp_post_frame w (R := C)
      (P := fun r => Connectives.pure (r = 1) ∗ₙ pt 1) (Q := Q) ?_
    intro r
    by_cases hr : r = 1
    · subst r
      have hpre : ((Connectives.pure (1 = 1) ∗ₙ pt 1) ∗ₙ C) = (pt 1 ∗ₙ C) := by
        rw [BI.pure_eq_emp rfl, BI.unit]
      have hMain : pt 1 ∗ₙ C ⊢ₙ Q 1 := by
        dsimp only [Q, acquired]
        rw [ite_eq_right (by decide : ¬ (1 : Nat) = 0)]
        refine Complete.trans (BI.sep_left_affine _ _) ?_
        exact Complete.trans hPtB BI.sep_emp.mpr
      exact Complete.trans (BI.entails_of_eq hpre) hMain
    · have hpF : Connectives.pure (r = 1) ⊢ₙ (Connectives.pure False : PropS) :=
        BI.pure_mono (fun h => hr h)
      have h1 : (Connectives.pure (r = 1) ∗ₙ pt 1) ∗ₙ C ⊢ₙ
          (Connectives.pure False ∗ₙ pt 1) ∗ₙ C :=
        BI.sep_mono (BI.sep_mono hpF Complete.refl) Complete.refl
      have h2 : (Connectives.pure False ∗ₙ pt 1) ∗ₙ C ⊢ₙ
          (Connectives.pure False : PropS) :=
        Complete.trans (BI.sep_left_affine _ _) (BI.sep_left_affine _ _)
      exact Complete.trans (Complete.trans h1 h2) (BI.false_elim (Q r))
  have hDisj : ((pt 0 ∗ₙ locked ∗ₙ D) ∨ₙ pt 1) ∗ₙ C ⊢ₙ wp w E (.cas 0 1) Q :=
    Complete.trans BI.sep_or_right (BI.or_elim hLeft hRight)
  have hEqB : (B ∗ₙ C) = (((pt 0 ∗ₙ locked ∗ₙ D) ∨ₙ pt 1) ∗ₙ C) := by
    rw [hBody]
  exact Complete.trans (BI.entails_of_eq hEqB) hDisj

theorem tryAcquire : isLock P ⊢ WP (Expr.cas 0 1) { v => acquired P v } := by
  iintro #HL
  icases HL with ⟨%c,HC,Hi⟩
  iapply (openAtomic ns (body c) (casAtomic 0 1) (V.codec P c) (acquired P)
    (takeStep P c _ (cas 0 0 1) (cas 1 0 1)))
  iframe

def spin (tag : Nat) : Expr :=
  .seq (.cas 0 1) fun v => if v = 0 then .ret 0 else .call tag 0

theorem spinBody (tag : Nat) : uniform =>
    (□ { isLock P } (tag 0) { locked ∗ P }) ∗ isLock P ⊢
      WP (spin tag) { locked ∗ P } := by
  wp_library
  unfold spin
  iintro ⟨#IH,#HL⟩
  wp_apply (tryAcquire P) using [] as v Hv
  by_cases h : v = 0
  · rw [ite_eq_left h]
    wp_ret
    isimp only [acquired, ite_eq_left h] at Hv
    iexact Hv
  · rw [ite_eq_right h]
    iapply IH
    iframe #

theorem acquire {tag : Nat} (code : p.code tag 0 = some (spin tag)) :
    isLock P ⊢ WP (tag 0) { locked ∗ P } :=
  loop_spec (world p.code) ⊤ (.call tag 0) (spin tag) (isLock P)
    (fun _ => locked ∗ P) (entry code) (spinBody P tag)

/-- The free branch contradicts exclusive ticket ownership. In the held
branch, encode P and put both the ticket and the payload back. -/
theorem putStep (c : Vault.Formula User) (E : CoPset)
    (store : pt 1 ⊢ WP (Expr.store 0) @ E { r => ⌜r = 0⌝ ∗ pt 0 }) :
    V.denote (body c) ∗ (V.codec P c ∗ locked ∗ P) ⊢
      WP (Expr.store 0) @ E { V.denote (body c) ∗ emp } := by
  let w : World (lang p.code) PropS := world p.code
  let D := V.denote c
  let B := V.denote (body c)
  let C := V.codec P c
  let Rest : PropS := C ∗ₙ locked ∗ₙ P
  let Q : PropS := B ∗ₙ emp
  change B ∗ₙ (C ∗ₙ locked ∗ₙ P) ⊢ₙ wp w E (.store 0) (fun _ => Q)
  have hBody := denote_body c
  change B = ((pt 0 ∗ₙ locked ∗ₙ D) ∨ₙ pt 1) at hBody
  have hFree : (pt 0 ∗ₙ locked ∗ₙ D) ∗ₙ Rest ⊢ₙ wp w E (.store 0) (fun _ => Q) := by
    let other : PropS := pt 0 ∗ₙ (D ∗ₙ (C ∗ₙ P))
    have hEq : ((pt 0 ∗ₙ locked ∗ₙ D) ∗ₙ Rest) = ((locked ∗ₙ locked) ∗ₙ other) := by
      dsimp [Rest, other]
      ac_rfl
    have hContr : (locked ∗ₙ locked) ∗ₙ other ⊢ₙ (Connectives.pure False : PropS) :=
      Complete.trans
        (BI.sep_left (Memory.exclusive ticketName 1 1) (R := other))
        (BI.sep_left_affine _ _)
    exact Complete.trans (BI.entails_of_eq hEq)
      (Complete.trans hContr (BI.false_elim _))
  have hHeld : pt 1 ∗ₙ Rest ⊢ₙ wp w E (.store 0) (fun _ => Q) := by
    refine Complete.trans (BI.sep_left store (R := Rest)) ?_
    refine wp_post_frame w (R := Rest)
      (P := fun r => Connectives.pure (r = 0) ∗ₙ pt 0) ?_
    intro r
    by_cases hr : r = 0
    · subst r
      have hpre : ((Connectives.pure (0 = 0) ∗ₙ pt 0) ∗ₙ Rest) = (pt 0 ∗ₙ Rest) := by
        rw [BI.pure_eq_emp rfl, BI.unit]
      have hBuild : pt 0 ∗ₙ Rest ⊢ₙ (pt 0 ∗ₙ locked ∗ₙ D) := by
        dsimp [Rest]
        let hCP : C ∗ₙ P ⊢ₙ D :=
          Complete.trans (BI.entails_of_eq (BI.comm (P := C) (Q := P)))
            (codec_denote_intro (P := P) (c := c))
        let hInner : locked ∗ₙ (C ∗ₙ P) ⊢ₙ locked ∗ₙ D := BI.sep_right hCP
        have hEq : (pt 0 ∗ₙ (C ∗ₙ (locked ∗ₙ P))) =
            (pt 0 ∗ₙ (locked ∗ₙ (C ∗ₙ P))) := by ac_rfl
        exact Complete.trans (BI.entails_of_eq hEq) (BI.sep_right hInner)
      have hMain : pt 0 ∗ₙ Rest ⊢ₙ Q := by
        refine Complete.trans hBuild ?_
        dsimp only [Q]
        rw [hBody]
        exact Complete.trans (BI.or_intro_l (Q := pt 1)) BI.sep_emp.mpr
      exact Complete.trans (BI.entails_of_eq hpre) hMain
    · have hpF : Connectives.pure (r = 0) ⊢ₙ (Connectives.pure False : PropS) :=
        BI.pure_mono (fun h => hr h)
      have h1 : (Connectives.pure (r = 0) ∗ₙ pt 0) ∗ₙ Rest ⊢ₙ
          (Connectives.pure False ∗ₙ pt 0) ∗ₙ Rest :=
        BI.sep_mono (BI.sep_mono hpF Complete.refl) Complete.refl
      have h2 : (Connectives.pure False ∗ₙ pt 0) ∗ₙ Rest ⊢ₙ
          (Connectives.pure False : PropS) :=
        Complete.trans (BI.sep_left_affine _ _) (BI.sep_left_affine _ _)
      exact Complete.trans (Complete.trans h1 h2) (BI.false_elim Q)
  have hDisj : ((pt 0 ∗ₙ locked ∗ₙ D) ∨ₙ pt 1) ∗ₙ Rest ⊢ₙ
      wp w E (.store 0) (fun _ => Q) :=
    Complete.trans BI.sep_or_right (BI.or_elim hFree hHeld)
  have hEqB : (B ∗ₙ (C ∗ₙ locked ∗ₙ P)) =
      (((pt 0 ∗ₙ locked ∗ₙ D) ∨ₙ pt 1) ∗ₙ Rest) := by
    rw [hBody]
  exact Complete.trans (BI.entails_of_eq hEqB) hDisj

theorem release :
    isLock P ∗ locked ∗ P ⊢ WP (Expr.store 0) { emp } := by
  iintro ⟨#HL,Ht,HP⟩
  icases HL with ⟨%c,HC,Hi⟩
  iapply (openAtomic ns (body c) (storeAtomic 0) (V.codec P c ∗ locked ∗ P)
    (fun _ => emp) (putStep P c _ (write 1 0)))
  iframe

end Noel.Shared.SpinLock
