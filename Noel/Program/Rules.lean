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

/-- Postcondition transformation with one linear continuation. -/
theorem wp_wand :
    wp w E e P ∗ₙ (all fun v => P v -∗ₙ Q v) ⊢ₙ wp w E e Q := by
  sorry -- GAP R1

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
  BI.entails_trans (BI.sep_mono BI.entails_refl
    (BI.all_intro fun _ => BI.wand_intro BI.sep_symm)) (wp_wand w)

/-- No second WP or frame quantifier is needed once the ordinary frame rule holds. -/
theorem wp_frame_core : Frame.core (wp w E e) = wp w E e :=
  (Frame.fixed_iff _).mpr fun _ R => wp_frame w R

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
