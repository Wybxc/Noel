import Noel.Program.WP
import Noel.Program.Context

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

theorem wp_post_frame {R : A} (k : ∀ v, P v ∗ₙ R ⊢ₙ Q v) :
    wp w E e P ∗ₙ R ⊢ₙ wp w E e Q :=
  (programLift .nu L A).eval_transport ⟨w,E,e⟩ k

theorem twp_post_frame {R : A} (k : ∀ v, P v ∗ₙ R ⊢ₙ Q v) :
    twp w E e P ∗ₙ R ⊢ₙ twp w E e Q :=
  (programLift .mu L A).eval_transport ⟨w,E,e⟩ k

/-- Postcondition transformation with one linear continuation. -/
theorem wp_wand :
    wp w E e P ∗ₙ (all fun v => P v -∗ₙ Q v) ⊢ₙ wp w E e Q :=
  wp_post_frame w fun v => Complete.trans BI.sep_symm (BI.wand_elim (BI.all_elim v))

theorem twp_wand :
    twp w E e P ∗ₙ (all fun v => P v -∗ₙ Q v) ⊢ₙ twp w E e Q :=
  twp_post_frame w fun v => Complete.trans BI.sep_symm (BI.wand_elim (BI.all_elim v))

/-- Operational sequencing in each context. Only a certified evaluation context
may plug the hole. The inner evaluation is the point of the continuation lifting. -/
theorem lift_bind (k : FP.Kind) {Γ : Type} (c : Γ → Computation L A)
    (K : Γ → L.Expr → L.Expr) (h : ∀ x, L.IsCtx (K x)) (Φ : Fiber.Pred (Γ × L.Val) A) :
    Fiber.Below ((programLift k L A).run c (fun z =>
      (programLift k L A).eval { c z.1 with expr := K z.1 (L.ofVal z.2) }
        (fun v => Φ (z.1,v))))
      ((programLift k L A).run (fun x => { c x with expr := K x (c x).expr }) Φ) := by
  sorry -- GAP R2

theorem wp_bind {K : L.Expr → L.Expr} (h : L.IsCtx K) :
    wp w E e (fun v => wp w E (K (L.ofVal v)) Q) ⊢ₙ wp w E (K e) Q :=
  lift_bind .nu (fun _ : Unit => ⟨w,E,e⟩) (fun _ => K) (fun _ => h) (Fiber.pull Prod.snd Q) ()

theorem twp_bind {K : L.Expr → L.Expr} (h : L.IsCtx K) :
    twp w E e (fun v => twp w E (K (L.ofVal v)) Q) ⊢ₙ twp w E (K e) Q :=
  lift_bind .mu (fun _ : Unit => ⟨w,E,e⟩) (fun _ => K) (fun _ => h) (Fiber.pull Prod.snd Q) ()

/-- The same physical step can lead into an ordinary WP or a group closure. -/
theorem step_pure (X : Family L A) (h : L.PureStep e e') :
    X ⟨E, e', Q⟩ ⊢ₙ stepWP w X ⟨E, e, Q⟩ := by
  simp only [stepWP_eq, h.nonvalue]
  refine BI.all_intro fun s => BI.wand_intro (Complete.trans BI.sep_symm ?_)
  refine Complete.trans (reserve (LawfulSet.empty_subset (s := E))) (MaskedUpdate.mono ?_)
  refine BI.and_intro (BI.pure_intro ⟨_, _, _, h.progress s⟩) ?_
  refine BI.all_intro fun _ => BI.all_intro fun _ => BI.all_intro fun _ => BI.pure_imp fun hs => ?_
  obtain ⟨rfl, rfl, rfl⟩ := h.unique hs
  exact Complete.trans frame_right (MaskedUpdate.mono
    (Complete.trans BI.emp_sep.mp (BI.sep_right BI.sep_emp.mpr)))

theorem wp_pure_step (h : L.PureStep e e') :
    wp w E e' Q ⊢ₙ wp w E e Q := by
  rw [wp_eq w E e' Q]
  exact BI.entails_trans (step_pure w (FP.greatest (stepWP w)) h) (wp_unfold w E e Q).mpr

theorem twp_return (v : L.Val) :
    Q v ⊢ₙ twp w E (L.ofVal v) Q :=
  Complete.trans MaskedUpdate.intro (twp_value w E v Q).mpr

theorem twp_pure_step (h : L.PureStep e e') :
    twp w E e' Q ⊢ₙ twp w E e Q := by
  rw [twp_eq w E e' Q]
  exact Complete.trans (step_pure w (FP.least (stepWP w)) h) (twp_unfold w E e Q).mpr

/-- The entire child WP is transferred to the new thread at the full mask.
The parent learns only the immediate return value of the spawn instruction. -/
theorem wp_fork {child : L.Expr} {v : L.Val} (h : L.ForkStep e child v) :
    wp w ⊤ child w.forkPost ⊢ₙ wp w E e (fun r => Connectives.pure (r = v)) := by
  sorry -- GAP R7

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
  (programLift .mu L A).core ⟨w,E,e⟩

/-- No second WP or frame quantifier is needed once the ordinary frame rule holds. -/
theorem wp_frame_core : Frame.core (wp w E e) = wp w E e :=
  (programLift .nu L A).core ⟨w,E,e⟩

open scoped Noel.Fiber in
theorem wp_contextual_frame {Γ : Type} (m : Γ → CoPset) (a : Γ → L.Expr)
    (Φ : Fiber.Pred (Γ × L.Val) A) (R : Fiber.Pred Γ A) :
    Fiber.Below (contextual w m a Φ ∗ₙ R)
      (contextual w m a (Φ ∗ₙ Fiber.pull Prod.fst R)) :=
  (programLift .nu L A).frame (fun x => ⟨w,m x,a x⟩) Φ R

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
