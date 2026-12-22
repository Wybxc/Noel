import Noel.Program.WP

/-! The public call rule is ordinary WP elimination. Proof gaps are tracked in
docs/ProofStatus.md. Do not rely on any theorem depending on sorryAx. -/
namespace Noel
open Iris.Std Connectives MaskedUpdate
open scoped Noel.Logic

variable {L : Language} {A : Type} [BI A] [MaskedUpdate A] (w : World L A)
variable {E : CoPset} {e e' : L.Expr} {P Q : L.Val → A}

theorem wp_return (v : L.Val) :
    Q v ⊢ₙ wp w E (L.ofVal v) Q :=
  BI.entails_trans MaskedUpdate.intro (wp_value w E v Q).mpr

/-- A resource accompanies the main residual thread and converts its post.
No resource is duplicated for a forked child. -/
inductive PostFrame (L : Language) (A : Type) [BI A] :
    Query L A → Query L A → A → Prop where
  | change {E e P Q R} (h : ∀ v, P v ∗ₙ R ⊢ₙ Q v) :
    PostFrame L A ⟨E,e,P⟩ ⟨E,e,Q⟩ R

omit [MaskedUpdate A] in
private theorem pure_frame {p : Prop} {R : A} :
    Connectives.pure p ∗ₙ R ⊢ₙ Connectives.pure p :=
  BI.wand_elim (BI.pure_spec.mpr fun hp _ => BI.wand_intro (BI.pure_intro hp))

omit [MaskedUpdate A] in
private theorem use_pure {p : Prop} {R T : A} (hp : p)
    (h : R ⊢ₙ Connectives.pure p →ₙ T) : R ⊢ₙ T :=
  Complete.trans (BI.and_intro Complete.refl (BI.pure_intro hp)) (BI.imp_elim h)

theorem step_post_frame {X Y : Family L A} (h : FP.Carries (PostFrame L A) X Y) :
    FP.Carries (PostFrame L A) (stepWP w X) (stepWP w Y) := by
  have same : FP.Below X Y := fun q =>
    Complete.trans BI.sep_emp.mpr (h (.change fun _ => BI.sep_emp.mp))
  intro i j R rel
  cases rel with
  | @change E e P Q _ k =>
    simp only [stepWP]
    cases L.toVal e with
    | some v => exact Complete.trans frame_right (MaskedUpdate.mono (k v))
    | none =>
      refine BI.all_intro fun s => BI.wand_intro ?_
      rw [BI.assoc, BI.comm (P := R), ← BI.assoc]
      refine Complete.trans (BI.sep_left (BI.wand_elim (BI.all_elim s))) ?_
      refine Complete.trans frame_right (MaskedUpdate.mono ?_)
      refine BI.and_intro (Complete.trans (BI.sep_left BI.and_elim_l) pure_frame) ?_
      refine BI.all_intro fun e' => BI.all_intro fun s' => BI.all_intro fun fs =>
        BI.pure_imp fun hs => ?_
      refine Complete.trans (BI.sep_left (use_pure hs (Complete.trans BI.and_elim_r
        (Complete.trans (BI.all_elim e') (Complete.trans (BI.all_elim s') (BI.all_elim fs)))))) ?_
      refine Complete.trans frame_right (MaskedUpdate.mono ?_)
      rw [BI.assoc]
      apply BI.sep_right
      rw [BI.assoc, BI.comm (P := children w X fs), ← BI.assoc]
      exact BI.sep_mono (h (.change k)) (children_mono w same fs)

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

/-- Simulation of evaluation contexts. -/
theorem wp_bind {K : L.Expr → L.Expr} (h : L.IsCtx K) :
    wp w E e (fun v => wp w E (K (L.ofVal v)) Q) ⊢ₙ wp w E (K e) Q := by
  sorry -- GAP R2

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
    wp w E e' Q ⊢ₙ wp w E e Q :=
  BI.entails_trans (step_pure w (FP.greatest (stepWP w)) h) (wp_unfold w E e Q).mpr

theorem twp_return (v : L.Val) :
    Q v ⊢ₙ twp w E (L.ofVal v) Q :=
  Complete.trans MaskedUpdate.intro (twp_value w E v Q).mpr

theorem twp_pure_step (h : L.PureStep e e') :
    twp w E e' Q ⊢ₙ twp w E e Q :=
  Complete.trans (step_pure w (FP.least (stepWP w)) h) (twp_unfold w E e Q).mpr

/-- Same-mask absorption. -/
theorem fupd_wp : shift E E (wp w E e Q) ⊢ₙ wp w E e Q := by
  sorry -- GAP R4

/-- Access to a different mask spans exactly one physical step. -/
theorem wp_atomic {E' : CoPset} (h : L.Atomic e) :
    shift E E' (wp w E' e (fun v => shift E' E (Q v))) ⊢ₙ wp w E e Q := by
  sorry -- GAP R5

theorem wp_frame (R : A) :
    wp w E e P ∗ₙ R ⊢ₙ wp w E e (fun v => (P v ∗ₙ R)) :=
  wp_post_frame w fun _ => Complete.refl

theorem twp_frame (R : A) :
    twp w E e P ∗ₙ R ⊢ₙ twp w E e (fun v => P v ∗ₙ R) :=
  twp_post_frame w fun _ => Complete.refl

theorem twp_frame_core : Frame.core (twp w E e) = twp w E e :=
  (Frame.fixed_iff _).mpr fun _ R => twp_frame w R

/-- No second WP or frame quantifier is needed once the ordinary frame rule holds. -/
theorem wp_frame_core : Frame.core (wp w E e) = wp w E e :=
  (Frame.fixed_iff _).mpr fun _ R => wp_frame w R

open scoped Noel.Fiber in
theorem wp_contextual_frame {Γ : Type} (m : Γ → CoPset) (a : Γ → L.Expr)
    (Φ : Fiber.Pred (Γ × L.Val) A) (R : Fiber.Pred Γ A) :
    Fiber.Below (contextual w m a Φ ∗ₙ R)
      (contextual w m a (Φ ∗ₙ Fiber.pull Prod.fst R)) :=
  Frame.contextual_frame (fun x => wp w (m x) (a x)) (fun _ _ r => wp_frame w r) Φ R

theorem wp_cut {K : L.Expr → L.Expr} (h : L.IsCtx K) :
    wp w E e P ∗ₙ (all fun v => P v -∗ₙ wp w E (K (L.ofVal v)) Q) ⊢ₙ wp w E (K e) Q :=
  BI.entails_trans (wp_wand w) (wp_bind w h)

theorem wp_seq_cut [L.HasSeq] {k : L.Val → L.Expr} :
    wp w E e P ∗ₙ (all fun v => P v -∗ₙ wp w E (k v) Q) ⊢ₙ wp w E (w.seq e k) Q :=
  BI.entails_trans
    (BI.sep_right (BI.all_mono fun v =>
      BI.wand_right (wp_pure_step w (Language.HasSeq.ret (L := L) v k))))
    (wp_cut w (Language.HasSeq.ctx (L := L) k))

end Noel
