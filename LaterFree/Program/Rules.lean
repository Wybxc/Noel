import LaterFree.Program.WP

/-! The public call rule is ordinary WP elimination. Proof gaps are tracked in
docs/ProofStatus.md. Do not rely on any theorem depending on sorryAx. -/
namespace LaterFree
open Iris Iris.Std Iris.BI

variable {L : Language} {A : Type} [BI A] [BIFUpdate A] (w : World L A)
variable {E : CoPset} {e e' : L.Expr} {P Q : L.Val → A}

theorem wp_return (v : L.Val) :
    Q v ⊢ wp w E (L.ofVal v) Q :=
  BI.entails_trans fupd_intro (wp_value w E v Q).mpr

/-- Postcondition transformation with one linear continuation. -/
theorem wp_wand :
    wp w E e P ∗ (∀ v, P v -∗ Q v) ⊢ wp w E e Q := by
  sorry -- GAP R1

/-- Simulation of evaluation contexts. -/
theorem wp_bind {K : L.Expr → L.Expr} (h : L.IsCtx K) :
    wp w E e (fun v => wp w E (K (L.ofVal v)) Q) ⊢ wp w E (K e) Q := by
  sorry -- GAP R2

/-- Lifting a deterministic state-preserving reduction. -/
theorem wp_pure_step (h : L.PureStep e e') :
    wp w E e' Q ⊢ wp w E e Q := by
  sorry -- GAP R3

/-- Same-mask absorption. -/
theorem fupd_wp : (|={E}=> wp w E e Q) ⊢ wp w E e Q := by
  sorry -- GAP R4

/-- Access to a different mask spans exactly one physical step. -/
theorem wp_atomic {E' : CoPset} (h : L.Atomic e) :
    (|={E,E'}=> wp w E' e (fun v => iprop(|={E',E}=> Q v))) ⊢ wp w E e Q := by
  sorry -- GAP R5

theorem wp_frame (R : A) :
    wp w E e P ∗ R ⊢ wp w E e (fun v => iprop(P v ∗ R)) :=
  BI.entails_trans (BI.sep_mono BI.entails_refl
    (forall_intro fun _ => BI.wand_intro BI.sep_symm)) (wp_wand w)

theorem wp_cut {K : L.Expr → L.Expr} (h : L.IsCtx K) :
    wp w E e P ∗ (∀ v, P v -∗ wp w E (K (L.ofVal v)) Q) ⊢ wp w E (K e) Q :=
  BI.entails_trans (wp_wand w) (wp_bind w h)

theorem wp_seq_cut [L.HasSeq] {k : L.Val → L.Expr} :
    wp w E e P ∗ (∀ v, P v -∗ wp w E (k v) Q) ⊢ wp w E (w.seq e k) Q :=
  BI.entails_trans
    (sep_mono_right (forall_mono fun v =>
      wand_mono_right (wp_pure_step w (Language.HasSeq.ret (L := L) v k))))
    (wp_cut w (Language.HasSeq.ctx (L := L) k))

end LaterFree
