import Noel.Core.Frame
import Noel.Program.WP
import Noel.Program.Context

/-! The public call rule is ordinary WP elimination. Both fixed points admit
sequencing through a certified evaluation context. -/
namespace Noel
open Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

variable {L : Language} {A : Type} [BI A] [MaskedUpdate A] (w : World L A)
variable {E : CoPset} {e e' : L.Expr} {P Q : L.Val → A}

theorem wp_return (v : L.Val) :
    Q v ⊢ₙ wp w E (L.ofVal v) Q :=
  BI.entails_trans MaskedUpdate.intro (wp_value w E v Q).mpr

theorem wp_post_frame {R : A} (k : ∀ v, P v ∗ₙ R ⊢ₙ Q v) :
    wp w E e P ∗ₙ R ⊢ₙ wp w E e Q :=
  FP.carriesGreatest (step_mono w) (step_post_frame w) (.change k)

theorem twp_post_frame {R : A} (k : ∀ v, P v ∗ₙ R ⊢ₙ Q v) :
    twp w E e P ∗ₙ R ⊢ₙ twp w E e Q :=
  FP.carriesLeast (step_mono w) (step_post_frame w) (.change k)

/-- Postcondition transformation with one linear continuation. -/
theorem wp_wand :
    wp w E e P ∗ₙ (all fun v => P v -∗ₙ Q v) ⊢ₙ wp w E e Q :=
  wp_post_frame w fun v => Complete.trans BI.sep_symm (BI.wand_elim (BI.all_elim v))

theorem twp_wand :
    twp w E e P ∗ₙ (all fun v => P v -∗ₙ Q v) ⊢ₙ twp w E e Q :=
  twp_post_frame w fun v => Complete.trans BI.sep_symm (BI.wand_elim (BI.all_elim v))

private theorem shift_all {E F : CoPset} {ι : Sort _} (G : ι → A) :
    shift E F (all G) ⊢ₙ all fun i => shift E F (G i) :=
  BI.all_intro fun i => MaskedUpdate.mono (BI.all_elim i)

theorem absorb_stepWP (X : Family L A) (q : Query L A) :
    shift q.mask q.mask (stepWP w X q) ⊢ₙ stepWP w X q := by
  rw [stepWP]
  cases L.toVal q.expr with
  | some v => exact MaskedUpdate.trans
  | none =>
      refine Complete.trans (shift_all (fun s =>
        w.state s -∗ₙ shift q.mask ∅
          (Connectives.pure (L.Reducible q.expr s) ∧ₙ
            all fun e' => all fun s' => all fun fs =>
              Connectives.pure (L.step q.expr s e' s' fs) →ₙ
                shift ∅ q.mask
                  (w.state s' ∗ₙ X ⟨q.mask, e', q.post⟩ ∗ₙ children w X fs)))) ?_
      apply BI.all_intro
      intro s
      refine Complete.trans (BI.all_elim s) ?_
      apply BI.wand_intro
      refine Complete.trans MaskedUpdate.frame_right ?_
      refine Complete.trans (MaskedUpdate.mono (BI.wand_elim Complete.refl)) ?_
      exact MaskedUpdate.trans

/-- Sequencing through a certified evaluation context preserves partial correctness. -/
theorem wp_bind {K : L.Expr → L.Expr} (h : L.IsCtx K) :
    wp w E e (fun v => wp w E (K (L.ofVal v)) Q) ⊢ₙ wp w E (K e) Q := by
  let X : Family L A := FP.greatest (stepWP w)
  let P : L.Val → A := fun v => X ⟨E, K (L.ofVal v), Q⟩
  let Y : Family L A := fun q =>
    X q ∨ₙ someOf (fun a : L.Expr =>
      someOf fun (_ : q.mask = E ∧ q.post = Q ∧ K a = q.expr) =>
        X ⟨E, a, P⟩)
  have hXtoFY : ∀ q, X q ⊢ₙ stepWP w Y q := fun q =>
    Complete.trans (FP.unfoldGreatest (step_mono w) q).mp
      (step_mono w (fun _ => BI.or_intro_l) q)
  have hXtoYspec (a : L.Expr) :
      X ⟨E, a, P⟩ ⊢ₙ Y ⟨E, K a, Q⟩ := by
    refine Complete.trans ?_ (BI.or_intro_r (P := X ⟨E, K a, Q⟩))
    refine BI.witness a ?_
    exact BI.witness (⟨rfl, rfl, rfl⟩ : E = E ∧ Q = Q ∧ K a = K a) Complete.refl
  have hXtoY : FP.Below X Y := fun q => BI.or_intro_l
  have hY : FP.Below Y (stepWP w Y) := by
    intro q
    rcases q with ⟨m, ex, post⟩
    apply BI.or_elim
    · exact hXtoFY ⟨m, ex, post⟩
    · apply BI.some_elim
      intro a
      apply BI.some_elim
      intro hp
      obtain ⟨hm, hpost, hex⟩ := hp
      change m = E at hm
      change post = Q at hpost
      change K a = ex at hex
      subst m
      subst post
      subst ex
      cases hv : L.toVal a with
      | some v =>
          have ha : L.ofVal v = a := L.of_to hv
          subst a
          have hsrc : X ⟨E, L.ofVal v, P⟩ ⊢ₙ
              shift E E (X ⟨E, K (L.ofVal v), Q⟩) := by
            refine Complete.trans (FP.unfoldGreatest (step_mono w) ⟨E, L.ofVal v, P⟩).mp ?_
            rw [stepWP]
            simp only [L.to_of]
            exact Complete.refl
          refine Complete.trans hsrc ?_
          refine Complete.trans
            (MaskedUpdate.mono (hXtoFY ⟨E, K (L.ofVal v), Q⟩)) ?_
          exact absorb_stepWP w Y ⟨E, K (L.ofVal v), Q⟩
      | none =>
          have hn : L.toVal a = none := hv
          refine Complete.trans (FP.unfoldGreatest (step_mono w) ⟨E, a, P⟩).mp ?_
          rw [stepWP, stepWP]
          simp only [hn, h.nonvalue hn]
          let Src : L.State → A := fun s =>
            Connectives.pure (L.Reducible a s) ∧ₙ
              all fun e' => all fun s' => all fun fs =>
                Connectives.pure (L.step a s e' s' fs) →ₙ
                  shift ∅ E (w.state s' ∗ₙ X ⟨E, e', P⟩ ∗ₙ children w X fs)
          let Tgt : L.State → A := fun s =>
            Connectives.pure (L.Reducible (K a) s) ∧ₙ
              all fun t => all fun s' => all fun fs =>
                Connectives.pure (L.step (K a) s t s' fs) →ₙ
                  shift ∅ E (w.state s' ∗ₙ Y ⟨E, t, Q⟩ ∗ₙ children w Y fs)
          change (all fun s => w.state s -∗ₙ shift E ∅ (Src s)) ⊢ₙ
            (all fun s => w.state s -∗ₙ shift E ∅ (Tgt s))
          apply BI.all_intro
          intro s
          apply BI.wand_intro
          have hget : (all fun s => w.state s -∗ₙ shift E ∅ (Src s)) ∗ₙ w.state s ⊢ₙ
              shift E ∅ (Src s) :=
            Complete.trans (BI.sep_left (BI.all_elim s) (R := w.state s))
              (BI.wand_elim Complete.refl)
          refine Complete.trans hget (MaskedUpdate.mono ?_)
          refine BI.and_intro ?_ ?_
          · refine Complete.trans BI.and_elim_l (BI.pure_mono ?_)
            intro hr
            rcases hr with ⟨e', s', fs, hst⟩
            exact ⟨K e', s', fs, h.lift hst⟩
          · apply BI.all_intro; intro t
            apply BI.all_intro; intro s'
            apply BI.all_intro; intro fs
            apply BI.pure_imp; intro hstepK
            obtain ⟨e0, hteq, hstepA⟩ := h.reflect hn hstepK
            subst t
            have hSrcApply : Src s ⊢ₙ
                shift ∅ E (w.state s' ∗ₙ X ⟨E, e0, P⟩ ∗ₙ children w X fs) := by
              refine Complete.trans BI.and_elim_r ?_
              refine Complete.trans (BI.all_elim e0) ?_
              refine Complete.trans (BI.all_elim s') ?_
              refine Complete.trans (BI.all_elim fs) ?_
              exact Complete.trans (BI.and_intro Complete.refl (BI.pure_intro hstepA))
                (BI.imp_elim Complete.refl)
            refine Complete.trans hSrcApply (MaskedUpdate.mono ?_)
            refine BI.sep_right ?_
            exact BI.sep_mono (hXtoYspec e0) (children_mono w hXtoY fs)
  have hYX : FP.Below Y X := FP.coinduct (F := stepWP w) hY
  have h0 : X ⟨E, e, P⟩ ⊢ₙ Y ⟨E, K e, Q⟩ := hXtoYspec e
  have h1 : Y ⟨E, K e, Q⟩ ⊢ₙ X ⟨E, K e, Q⟩ := hYX ⟨E, K e, Q⟩
  exact Complete.trans h0 h1

theorem twp_bind {K : L.Expr → L.Expr} (h : L.IsCtx K) :
    twp w E e (fun v => twp w E (K (L.ofVal v)) Q) ⊢ₙ twp w E (K e) Q := by
  classical
  let T : Family L A := FP.least (stepWP w)
  let P : L.Val → A := fun v => T ⟨E, K (L.ofVal v), Q⟩
  let X : Family L A := fun q =>
    if q.mask = E ∧ q.post = P then
      T q ∧ₙ T ⟨E, K q.expr, Q⟩
    else T q
  have hXT : FP.Below X T := by
    intro q
    dsimp only [X]
    split
    · exact BI.and_elim_l
    · exact Complete.refl
  have hXSpec (a : L.Expr) :
      X ⟨E, a, P⟩ = (T ⟨E, a, P⟩ ∧ₙ T ⟨E, K a, Q⟩) := by
    dsimp only [X]
    rw [ite_eq_left (show E = E ∧ P = P from ⟨rfl, rfl⟩)]
  have hClosed : FP.Below (stepWP w X) X := by
    intro q
    rcases q with ⟨m, ex, post⟩
    by_cases hc : m = E ∧ post = P
    · obtain ⟨hm, hp⟩ := hc
      subst m
      subst post
      have hXF : stepWP w X ⟨E, ex, P⟩ ⊢ₙ T ⟨E, ex, P⟩ :=
        Complete.trans (step_mono w hXT ⟨E, ex, P⟩)
          (FP.unfoldLeast (step_mono w) ⟨E, ex, P⟩).mpr
      have hSim : stepWP w X ⟨E, ex, P⟩ ⊢ₙ
          stepWP w T ⟨E, K ex, Q⟩ := by
        cases hv : L.toVal ex with
        | some v =>
            have hsrc : stepWP w X ⟨E, ex, P⟩ = shift E E (P v) := by
              rw [stepWP]
              simp only [hv]
            rw [hsrc]
            have hex : L.ofVal v = ex := L.of_to hv
            subst ex
            refine Complete.trans ?_
              (absorb_stepWP w T ⟨E, K (L.ofVal v), Q⟩)
            have hPv : P v = T ⟨E, K (L.ofVal v), Q⟩ := rfl
            rw [hPv]
            exact MaskedUpdate.mono
              (FP.unfoldLeast (step_mono w) ⟨E, K (L.ofVal v), Q⟩).mp
        | none =>
            have hn : L.toVal ex = none := hv
            rw [stepWP, stepWP]
            simp only [hn, h.nonvalue hn]
            let Src : L.State → A := fun s =>
              Connectives.pure (L.Reducible ex s) ∧ₙ
                all fun e' => all fun s' => all fun fs =>
                  Connectives.pure (L.step ex s e' s' fs) →ₙ
                    shift ∅ E (w.state s' ∗ₙ X ⟨E, e', P⟩ ∗ₙ children w X fs)
            let Tgt : L.State → A := fun s =>
              Connectives.pure (L.Reducible (K ex) s) ∧ₙ
                all fun t => all fun s' => all fun fs =>
                  Connectives.pure (L.step (K ex) s t s' fs) →ₙ
                    shift ∅ E (w.state s' ∗ₙ T ⟨E, t, Q⟩ ∗ₙ children w T fs)
            change (all fun s => w.state s -∗ₙ shift E ∅ (Src s)) ⊢ₙ
              (all fun s => w.state s -∗ₙ shift E ∅ (Tgt s))
            apply BI.all_intro
            intro s
            apply BI.wand_intro
            have hget : (all fun s => w.state s -∗ₙ shift E ∅ (Src s)) ∗ₙ w.state s ⊢ₙ
                shift E ∅ (Src s) :=
              Complete.trans (BI.sep_left (BI.all_elim s) (R := w.state s))
                (BI.wand_elim Complete.refl)
            refine Complete.trans hget (MaskedUpdate.mono ?_)
            refine BI.and_intro ?_ ?_
            · refine Complete.trans BI.and_elim_l (BI.pure_mono ?_)
              intro hr
              rcases hr with ⟨e', s', fs, hst⟩
              exact ⟨K e', s', fs, h.lift hst⟩
            · apply BI.all_intro; intro t
              apply BI.all_intro; intro s'
              apply BI.all_intro; intro fs
              apply BI.pure_imp; intro hstepK
              obtain ⟨e0, hteq, hstepA⟩ := h.reflect hn hstepK
              subst t
              have hSrcApply : Src s ⊢ₙ
                  shift ∅ E (w.state s' ∗ₙ X ⟨E, e0, P⟩ ∗ₙ children w X fs) := by
                refine Complete.trans BI.and_elim_r ?_
                refine Complete.trans (BI.all_elim e0) ?_
                refine Complete.trans (BI.all_elim s') ?_
                refine Complete.trans (BI.all_elim fs) ?_
                exact Complete.trans (BI.and_intro Complete.refl (BI.pure_intro hstepA))
                  (BI.imp_elim Complete.refl)
              refine Complete.trans hSrcApply (MaskedUpdate.mono ?_)
              refine BI.sep_right ?_
              have hSpec : X ⟨E, e0, P⟩ ⊢ₙ T ⟨E, K e0, Q⟩ := by
                rw [hXSpec e0]
                exact BI.and_elim_r
              exact BI.sep_mono hSpec (children_mono w hXT fs)
      have hTarget : stepWP w X ⟨E, ex, P⟩ ⊢ₙ T ⟨E, K ex, Q⟩ :=
        Complete.trans hSim (FP.unfoldLeast (step_mono w) ⟨E, K ex, Q⟩).mpr
      rw [show X ⟨E, ex, P⟩ = (T ⟨E, ex, P⟩ ∧ₙ T ⟨E, K ex, Q⟩) from hXSpec ex]
      exact BI.and_intro hXF hTarget
    · have hEqX : X ⟨m, ex, post⟩ = T ⟨m, ex, post⟩ := by
        dsimp only [X]
        rw [ite_eq_right hc]
      rw [hEqX]
      exact Complete.trans (step_mono w hXT ⟨m, ex, post⟩)
        (FP.unfoldLeast (step_mono w) ⟨m, ex, post⟩).mpr
  have hInd : FP.Below T X := FP.induct (F := stepWP w) hClosed
  have h0 : T ⟨E, e, P⟩ ⊢ₙ X ⟨E, e, P⟩ := hInd ⟨E, e, P⟩
  have h1 : X ⟨E, e, P⟩ ⊢ₙ T ⟨E, K e, Q⟩ := by
    rw [hXSpec e]
    exact BI.and_elim_r
  exact Complete.trans h0 h1

/-- The same physical step can lead into an ordinary WP or a group closure. -/
theorem step_pure (X : Family L A) (h : L.PureStep e e') :
    X ⟨E, e', Q⟩ ⊢ₙ stepWP w X ⟨E, e, Q⟩ := by
  simp only [stepWP, h.nonvalue]
  refine BI.all_intro fun s => BI.wand_intro (Complete.trans BI.sep_symm ?_)
  refine Complete.trans (reserve (LawfulSet.empty_subset (s := E))) (MaskedUpdate.mono ?_)
  refine BI.and_intro (BI.pure_intro ⟨_, _, _, h.progress s⟩) ?_
  refine BI.all_intro fun _ => BI.all_intro fun _ => BI.all_intro fun _ => BI.pure_imp fun hs => ?_
  obtain ⟨rfl, rfl, rfl⟩ := h.unique hs
  exact Complete.trans frame_right (MaskedUpdate.mono
    (Complete.trans BI.emp_sep.mp (BI.sep_right BI.sep_emp.mpr)))

theorem wp_pure_step (h : L.PureStep e e') :
    wp w E e' Q ⊢ₙ wp w E e Q := by
  exact BI.entails_trans (step_pure w (FP.greatest (stepWP w)) h) (wp_unfold w E e Q).mpr

theorem twp_return (v : L.Val) :
    Q v ⊢ₙ twp w E (L.ofVal v) Q :=
  Complete.trans MaskedUpdate.intro (twp_value w E v Q).mpr

theorem twp_pure_step (h : L.PureStep e e') :
    twp w E e' Q ⊢ₙ twp w E e Q := by
  exact Complete.trans (step_pure w (FP.least (stepWP w)) h) (twp_unfold w E e Q).mpr

/-- Lift one non-forking instruction with a value result. The state
interpretation and the client resource establish the physical premise.
Progress needs one transition. Every possible transition must be covered. -/
theorem twp_primitive {R : A} (G : L.State → Prop)
    (nonvalue : L.toVal e = none)
    (guard : ∀ s, w.state s ∗ₙ R ⊢ₙ Connectives.pure (G s))
    (progress : ∀ s, G s → L.Reducible e s)
    (result : ∀ s, G s → ∀ t s' fs, L.step e s t s' fs →
      ∃ v, t = L.ofVal v ∧ fs = [] ∧
        (w.state s ∗ₙ R ⊢ₙ shift E E (w.state s' ∗ₙ Q v))) :
    R ⊢ₙ twp w E e Q := by
  refine Complete.trans ?_ (twp_unfold w E e Q).mpr
  simp only [stepWP, nonvalue]
  refine BI.all_intro fun s => BI.wand_intro (Complete.trans BI.sep_symm ?_)
  refine Complete.trans (BI.and_intro Complete.refl (guard s))
    (BI.imp_elim (BI.pure_imp fun hs => ?_))
  refine Complete.trans (reserve (LawfulSet.empty_subset (s := E))) (MaskedUpdate.mono ?_)
  refine BI.and_intro (BI.pure_intro (progress s hs)) ?_
  refine BI.all_intro fun t => BI.all_intro fun s' => BI.all_intro fun fs =>
    BI.pure_imp fun h => ?_
  obtain ⟨v, rfl, rfl, update⟩ := result s hs t s' fs h
  refine Complete.trans frame_right (Complete.trans (MaskedUpdate.mono
    (Complete.trans BI.emp_sep.mp update)) (Complete.trans MaskedUpdate.trans ?_))
  exact MaskedUpdate.mono (BI.sep_right
    (Complete.trans (twp_return w (E := E) (Q := Q) v) BI.sep_emp.mpr))

private theorem step_fork (X : Family L A) {child : L.Expr} {v : L.Val}
    (h : L.ForkStep e child v)
    (ret : emp ⊢ₙ X ⟨E, L.ofVal v, fun r => Connectives.pure (r = v)⟩) :
    X ⟨⊤, child, w.forkPost⟩ ⊢ₙ stepWP w X ⟨E, e, fun r => Connectives.pure (r = v)⟩ := by
  simp only [stepWP, h.nonvalue]
  refine BI.all_intro fun s => BI.wand_intro (Complete.trans BI.sep_symm ?_)
  refine Complete.trans (reserve (LawfulSet.empty_subset (s := E))) (MaskedUpdate.mono ?_)
  refine BI.and_intro (BI.pure_intro ⟨L.ofVal v, s, [child], h.progress s⟩) ?_
  refine BI.all_intro fun _ => BI.all_intro fun _ => BI.all_intro fun _ =>
    BI.pure_imp fun hs => ?_
  obtain ⟨rfl, rfl, rfl⟩ := h.unique hs
  refine Complete.trans frame_right (MaskedUpdate.mono ?_)
  refine Complete.trans (BI.sep_mono ret (BI.sep_right BI.sep_emp.mpr)) ?_
  apply BI.entails_of_eq
  simp only [children, List.foldr]
  ac_rfl

/-- The entire child WP is transferred to the new thread at the full mask.
The parent learns only the immediate return value of the spawn instruction. -/
theorem wp_fork {child : L.Expr} {v : L.Val} (h : L.ForkStep e child v) :
    wp w ⊤ child w.forkPost ⊢ₙ wp w E e (fun r => Connectives.pure (r = v)) := by
  refine Complete.trans (step_fork w _ h ?_) (wp_unfold w E e _).mpr
  exact Complete.trans (BI.pure_intro rfl) (wp_return w (E := E)
    (Q := fun r => Connectives.pure (r = v)) v)

/-- For total correctness every child must itself terminate. -/
theorem twp_fork {child : L.Expr} {v : L.Val} (h : L.ForkStep e child v) :
    twp w ⊤ child w.forkPost ⊢ₙ twp w E e (fun r => Connectives.pure (r = v)) := by
  refine Complete.trans (step_fork w _ h ?_) (twp_unfold w E e _).mpr
  exact Complete.trans (BI.pure_intro rfl) (twp_return w (E := E)
    (Q := fun r => Connectives.pure (r = v)) v)

private theorem shift_pull {A0 B C : CoPset} {P R : A} :
    shift A0 B (shift B C P ∗ₙ R) ⊢ₙ shift A0 C (P ∗ₙ R) :=
  Complete.trans
    (MaskedUpdate.mono (MaskedUpdate.frame_right (E := B) (F := C) (P := P) (R := R)))
    MaskedUpdate.trans

private theorem absorb_fixed {X : Family L A} (h : ∀ q, X q ⊣⊢ₙ stepWP w X q) (q : Query L A) :
    shift q.mask q.mask (X q) ⊢ₙ X q :=
  Complete.trans (MaskedUpdate.mono (h q).mp) (Complete.trans (absorb_stepWP w X q) (h q).mpr)

theorem fupd_wp : shift E E (wp w E e Q) ⊢ₙ wp w E e Q :=
  absorb_fixed w (FP.unfoldGreatest (step_mono w)) ⟨E,e,Q⟩

theorem fupd_twp : shift E E (twp w E e Q) ⊢ₙ twp w E e Q :=
  absorb_fixed w (FP.unfoldLeast (step_mono w)) ⟨E,e,Q⟩

/-- Mask change needs the full unfolding equation. A pending specification
only admits step introduction, so it cannot justify this rule. -/
private theorem atomic_fixed {E' : CoPset} {X : Family L A}
    (unroll : ∀ q, X q ⊣⊢ₙ stepWP w X q) (h : L.Atomic e) :
    shift E E' (X ⟨E', e, fun v => shift E' E (Q v)⟩) ⊢ₙ X ⟨E,e,Q⟩ := by
  let Q' : L.Val → A := fun v => shift E' E (Q v)
  change shift E E' (X ⟨E', e, Q'⟩) ⊢ₙ X ⟨E, e, Q⟩
  refine Complete.trans ?_ (unroll ⟨E, e, Q⟩).mpr
  refine Complete.trans (MaskedUpdate.mono (unroll ⟨E', e, Q'⟩).mp) ?_
  simp only [stepWP, h.nonvalue]
  let R' : L.State → A := fun s =>
    Connectives.pure (L.Reducible e s) ∧ₙ
        all fun e' => all fun s' => all fun fs =>
          Connectives.pure (L.step e s e' s' fs) →ₙ
            shift ∅ E'
              (w.state s' ∗ₙ X ⟨E', e', Q'⟩ ∗ₙ children w X fs)
  let R : L.State → A := fun s =>
    Connectives.pure (L.Reducible e s) ∧ₙ
        all fun e' => all fun s' => all fun fs =>
          Connectives.pure (L.step e s e' s' fs) →ₙ
            shift ∅ E
              (w.state s' ∗ₙ X ⟨E, e', Q⟩ ∗ₙ children w X fs)
  change shift E E' (all fun s => w.state s -∗ₙ shift E' ∅ (R' s)) ⊢ₙ
    all fun s => w.state s -∗ₙ shift E ∅ (R s)
  refine Complete.trans (shift_all (E := E) (F := E')
    (fun s => w.state s -∗ₙ shift E' ∅ (R' s))) ?_
  apply BI.all_intro
  intro s
  refine Complete.trans (BI.all_elim s) ?_
  apply BI.wand_intro
  refine Complete.trans MaskedUpdate.frame_right ?_
  refine Complete.trans (MaskedUpdate.mono (BI.wand_elim Complete.refl)) ?_
  refine Complete.trans MaskedUpdate.trans ?_
  apply MaskedUpdate.mono
  change R' s ⊢ₙ R s
  dsimp only [R', R]
  apply BI.and_intro
  · exact BI.and_elim_l
  · refine Complete.trans BI.and_elim_r ?_
    apply BI.all_intro
    intro e'
    refine Complete.trans (BI.all_elim e') ?_
    apply BI.all_intro
    intro s'
    refine Complete.trans (BI.all_elim s') ?_
    apply BI.all_intro
    intro fs
    refine Complete.trans (BI.all_elim fs) ?_
    apply BI.pure_imp
    intro hs
    refine Complete.trans (BI.and_intro Complete.refl (BI.pure_intro hs)) ?_
    refine Complete.trans (BI.imp_elim Complete.refl) ?_
    obtain ⟨v, hv⟩ := h.returns hs
    have he : L.ofVal v = e' := L.of_to hv
    subst e'
    have hX' : X ⟨E', L.ofVal v, Q'⟩ ⊢ₙ shift E' E (Q v) := by
      rw [BI.equiv_iff.mpr (unroll _), step_value]
      exact MaskedUpdate.trans
    have hX : shift E E (Q v) ⊢ₙ X ⟨E, L.ofVal v, Q⟩ := by
      rw [BI.equiv_iff.mpr (unroll _), step_value]
      exact Complete.refl
    have hQev : Q v ⊢ₙ X ⟨E, L.ofVal v, Q⟩ :=
      Complete.trans (MaskedUpdate.intro (E := E) (P := Q v)) hX
    have hPayload : Q v ∗ₙ (w.state s' ∗ₙ children w X fs) ⊢ₙ
        w.state s' ∗ₙ X ⟨E, L.ofVal v, Q⟩ ∗ₙ children w X fs := by
      refine Complete.trans (BI.sep_left hQev) ?_
      have hEq : (X ⟨E, L.ofVal v, Q⟩ ∗ₙ (w.state s' ∗ₙ children w X fs)) =
          (w.state s' ∗ₙ (X ⟨E, L.ofVal v, Q⟩ ∗ₙ children w X fs)) := by ac_rfl
      exact BI.entails_of_eq hEq
    have hStep1 : w.state s' ∗ₙ X ⟨E', L.ofVal v, Q'⟩ ∗ₙ children w X fs ⊢ₙ
        w.state s' ∗ₙ shift E' E (Q v) ∗ₙ children w X fs :=
      BI.sep_right (BI.sep_mono hX' Complete.refl)
    have hArr : (w.state s' ∗ₙ shift E' E (Q v) ∗ₙ children w X fs) =
        (shift E' E (Q v) ∗ₙ (w.state s' ∗ₙ children w X fs)) := by ac_rfl
    have hPull : shift ∅ E'
          (shift E' E (Q v) ∗ₙ (w.state s' ∗ₙ children w X fs)) ⊢ₙ
        shift ∅ E (Q v ∗ₙ (w.state s' ∗ₙ children w X fs)) :=
      shift_pull
    have hSrc : shift ∅ E'
          (w.state s' ∗ₙ X ⟨E', L.ofVal v, Q'⟩ ∗ₙ children w X fs) ⊢ₙ
        shift ∅ E' (shift E' E (Q v) ∗ₙ (w.state s' ∗ₙ children w X fs)) :=
      Complete.trans (MaskedUpdate.mono hStep1)
        (MaskedUpdate.mono (BI.entails_of_eq hArr))
    exact Complete.trans hSrc
      (Complete.trans hPull (MaskedUpdate.mono hPayload))

theorem wp_atomic {E' : CoPset} (h : L.Atomic e) :
    shift E E' (wp w E' e (fun v => shift E' E (Q v))) ⊢ₙ wp w E e Q :=
  atomic_fixed w (Q := Q) (FP.unfoldGreatest (step_mono w)) h

theorem twp_atomic {E' : CoPset} (h : L.Atomic e) :
    shift E E' (twp w E' e (fun v => shift E' E (Q v))) ⊢ₙ twp w E e Q :=
  atomic_fixed w (Q := Q) (FP.unfoldLeast (step_mono w)) h

theorem wp_frame (R : A) :
    wp w E e P ∗ₙ R ⊢ₙ wp w E e (fun v => (P v ∗ₙ R)) :=
  wp_post_frame w fun _ => Complete.refl

theorem twp_frame (R : A) :
    twp w E e P ∗ₙ R ⊢ₙ twp w E e (fun v => P v ∗ₙ R) :=
  twp_post_frame w fun _ => Complete.refl

theorem twp_frame_core : Frame.core (twp w E e) = twp w E e :=
  (Frame.fixed_iff _).mpr (fun _ R => twp_frame w R)

/-- No second WP or frame quantifier is needed once the ordinary frame rule holds. -/
theorem wp_frame_core : Frame.core (wp w E e) = wp w E e :=
  (Frame.fixed_iff _).mpr (fun _ R => wp_frame w R)

theorem wp_cut {K : L.Expr → L.Expr} (h : L.IsCtx K) :
    wp w E e P ∗ₙ (all fun v => P v -∗ₙ wp w E (K (L.ofVal v)) Q) ⊢ₙ wp w E (K e) Q :=
  BI.entails_trans (wp_wand w) (wp_bind w h)

theorem wp_focus {a : L.Expr} {K : L.Expr → L.Expr} {k : L.Val → L.Expr}
    (frame : L.EvalFrame e a K k) :
    wp w E a P ∗ₙ (all fun v => P v -∗ₙ wp w E (k v) Q) ⊢ₙ wp w E e Q := by
  rw [← frame.fill]
  refine Complete.trans (BI.sep_right (BI.all_mono fun v => BI.wand_right ?_))
    (wp_cut w frame.ctx)
  rcases frame.resume v with eq | step
  · rw [eq]
    exact Complete.refl
  · exact wp_pure_step w step

theorem wp_seq_cut [L.HasSeq] {k : L.Val → L.Expr} :
    wp w E e P ∗ₙ (all fun v => P v -∗ₙ wp w E (k v) Q) ⊢ₙ wp w E (w.seq e k) Q :=
  wp_focus w Language.EvalFrame.seq

theorem twp_cut {K : L.Expr → L.Expr} (h : L.IsCtx K) :
    twp w E e P ∗ₙ (all fun v => P v -∗ₙ twp w E (K (L.ofVal v)) Q) ⊢ₙ twp w E (K e) Q :=
  BI.entails_trans (twp_wand w) (twp_bind w h)

theorem twp_focus {a : L.Expr} {K : L.Expr → L.Expr} {k : L.Val → L.Expr}
    (frame : L.EvalFrame e a K k) :
    twp w E a P ∗ₙ (all fun v => P v -∗ₙ twp w E (k v) Q) ⊢ₙ twp w E e Q := by
  rw [← frame.fill]
  refine Complete.trans (BI.sep_right (BI.all_mono fun v => BI.wand_right ?_))
    (twp_cut w frame.ctx)
  rcases frame.resume v with eq | step
  · rw [eq]
    exact Complete.refl
  · exact twp_pure_step w step

theorem twp_seq_cut [L.HasSeq] {k : L.Val → L.Expr} :
    twp w E e P ∗ₙ (all fun v => P v -∗ₙ twp w E (k v) Q) ⊢ₙ twp w E (w.seq e k) Q :=
  twp_focus w Language.EvalFrame.seq

end Noel
