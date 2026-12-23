import Noel.Canon.Hypotheses
import Noel.Program.Atomic
import Jingle.ProofMode

/-! Use IPM's own `imod` and `iinv` with program goals. Preserving the mask
uses only absorption. Changing masks requires a closed atomic operation. -/
namespace Noel.Carol
open Jingle.ProofMode Jingle.BI Jingle.Std
open scoped Noel.Logic

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A] {L : Language}

/- The goal selects E. Keep this below the usual IPM basic-update rules. -/
set_option synthInstance.checkSynthOrder false in
scoped instance (priority := low) elimBasicViaShift [BasicUpdate A] [Jingle.BIUpdateFUpdate A]
    (φ : Prop) (p : Bool) (io : InOut) (p' : Bool) (P P' Q R : A) (E : CoPset)
    [h : ElimModal φ p io p' (MaskedUpdate.shift E E P) P' Q R] :
    ElimModal φ p io p' iprop(|==> P) P' Q R where
  elim_modal hφ := by
    refine Complete.trans (Noel.BI.sep_left ?_) (h.elim_modal hφ)
    exact intuitionisticallyIf_mono (p := p) (Jingle.BIUpdateFUpdate.fupd_of_bupd (P := P) (E := E))

private theorem useOpening {E F : CoPset} (p : Bool) (io : InOut) {U P Q R : A}
    (opening : U ⊢ₙ MaskedUpdate.shift E F P)
    (h : MaskedUpdate.shift E F R ⊢ₙ Q) :
    ElimModal True p io false U P Q R where
  elim_modal _ := by
    refine Complete.trans (Noel.BI.sep_left
      (Complete.trans (intuitionisticallyIf_elim (p := p) (P := U)) opening)) ?_
    refine Complete.trans MaskedUpdate.frame_right ?_
    exact Complete.trans (MaskedUpdate.mono (Complete.trans Noel.BI.sep_symm
      (Noel.BI.wand_elim Complete.refl))) h

section
variable (w : World L A) (E : CoPset) (e : L.Expr) (Q : L.Val → A)
variable (p : Bool) (io : InOut) (P : A)

scoped instance (priority := high) elimUpdateWP :
    ElimModal True p io false (MaskedUpdate.shift E E P) P (wp w E e Q) (wp w E e Q) :=
  useOpening p io Complete.refl (fupd_wp w)

scoped instance (priority := high) elimUpdateTWP :
    ElimModal True p io false (MaskedUpdate.shift E E P) P (twp w E e Q) (twp w E e Q) :=
  useOpening p io Complete.refl (fupd_twp w)

scoped instance (priority := high) elimUpdateOpen (σ : Canon.Hypotheses w) :
    ElimModal True p io false (MaskedUpdate.shift E E P) P (σ.judges E e Q) (σ.judges E e Q) :=
  useOpening p io Complete.refl (σ.absorb)

end

scoped instance elimAtomicWP (w : World L A) E F (e : L.Expr) (Q : L.Val → A)
    (p : Bool) io (P : A) [ha : L.Atomic e] :
    ElimModal True p io false (MaskedUpdate.shift E F P) P (wp w E e Q)
      (wp w F e (fun v => MaskedUpdate.shift F E (Q v))) :=
  useOpening p io Complete.refl (wp_atomic w ha)

scoped instance elimAtomicTWP (w : World L A) E F (e : L.Expr) (Q : L.Val → A)
    (p : Bool) io (P : A) [ha : L.Atomic e] :
    ElimModal True p io false (MaskedUpdate.shift E F P) P (twp w E e Q)
      (twp w F e (fun v => MaskedUpdate.shift F E (Q v))) :=
  useOpening p io Complete.refl (twp_atomic w ha)

/- A bare atomic update opens through the same mask-change rules as an
ordinary update. Fixed points are never unfolded by generic typeclass search.
The continuation always owes the closing mask, even if E and F coincide. -/
section
variable {X Y : Type} (E F : CoPset) (α : X → A) (β Φ : X → Y → A)
variable (p : Bool) (io : InOut)

scoped instance openUpdateWP (w : World L A) (e : L.Expr) (Q : L.Val → A) [ha : L.Atomic e] :
    ElimModal True p io false (Atomic.update E F α β Φ)
      (Atomic.offer E F α β Φ (Atomic.update E F α β Φ)) (wp w E e Q)
      (wp w F e (fun v => MaskedUpdate.shift F E (Q v))) :=
  useOpening p io (Atomic.open_update E F α β Φ) (wp_atomic w ha)

scoped instance openUpdateTWP (w : World L A) (e : L.Expr) (Q : L.Val → A) [ha : L.Atomic e] :
    ElimModal True p io false (Atomic.update E F α β Φ)
      (Atomic.offer E F α β Φ (Atomic.update E F α β Φ)) (twp w E e Q)
      (twp w F e (fun v => MaskedUpdate.shift F E (Q v))) :=
  useOpening p io (Atomic.open_update E F α β Φ) (twp_atomic w ha)

end

omit [Persistence A] in
private theorem accessorRule {X B : Type} {E F : CoPset} (α β : X → A)
    (Q : B → A) {goal : A} (W : Noel.Frame.Transformer B A)
    (change : MaskedUpdate.shift E F (W (fun v => MaskedUpdate.shift F E (Q v))) ⊢ₙ goal)
    (carry : ∀ {P T : B → A} {S : A}, (∀ v, P v ∗ₙ S ⊢ₙ T v) → W P ∗ₙ S ⊢ₙ W T) :
    ElimAcc True (MaskedUpdate.shift E F) (MaskedUpdate.shift F E) α β (fun _ => none)
      goal (fun x => W (fun v => iprop(β x ∗ Q v))) where
  elim_acc := by
    intro _
    apply Noel.BI.wand_intro
    apply Noel.BI.wand_intro
    refine Complete.trans (Noel.BI.sep_left Noel.BI.emp_sep.mp) ?_
    refine Complete.trans Noel.BI.sep_symm (atomic_access (α := α) (β := β)
      (Q := Q) W change carry ?_)
    exact fun x => Complete.trans Noel.BI.sep_symm (Noel.BI.wand_elim (Noel.BI.all_elim x))

scoped instance accessWP (w : World L A) (E F : CoPset) (e : L.Expr) {X : Type}
    (α β : X → A) (Q : L.Val → A) [ha : L.Atomic e] :
    ElimAcc True (MaskedUpdate.shift E F) (MaskedUpdate.shift F E) α β (fun _ => none)
      (wp w E e Q) (fun x => wp w F e (fun v => iprop(β x ∗ Q v))) :=
  accessorRule α β Q (wp w F e) (wp_atomic w ha) (wp_post_frame w)

scoped instance accessTWP (w : World L A) (E F : CoPset) (e : L.Expr) {X : Type}
    (α β : X → A) (Q : L.Val → A) [ha : L.Atomic e] :
    ElimAcc True (MaskedUpdate.shift E F) (MaskedUpdate.shift F E) α β (fun _ => none)
      (twp w E e Q) (fun x => twp w F e (fun v => iprop(β x ∗ Q v))) :=
  accessorRule α β Q (twp w F e) (twp_atomic w ha) (twp_post_frame w)

end Noel.Carol
