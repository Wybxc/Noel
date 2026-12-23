import Noel.Core.FixedPoint
import Noel.Program.Language
import Noel.Core.Mask

/-! Each query fixes one expression, mask and postcondition. Recursive calls
can change all three, including the postcondition of each forked thread. -/
namespace Noel
open Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

structure World (L : Language) (A : Type) where
  state : L.State → A
  forkPost : L.Val → A

structure Query (L : Language) (A : Type) where
  mask : CoPset
  expr : L.Expr
  post : L.Val → A

abbrev Family (L : Language) (A : Type) := Query L A → A

variable {L : Language} {A : Type}

abbrev World.seq (_w : World L A) [L.HasSeq] (e : L.Expr) (k : L.Val → L.Expr) : L.Expr :=
  Language.HasSeq.seq (L := L) e k

variable [BI A] (w : World L A)

def children (X : Family L A) (fs : List L.Expr) : A :=
  fs.foldr (fun e rest => (X ⟨⊤, e, w.forkPost⟩ ∗ₙ rest)) emp

theorem children_mono {X Y : Family L A} (h : FP.Below X Y) (fs : List L.Expr) :
    children w X fs ⊢ₙ children w Y fs := by
  induction fs with
  | nil => exact BI.entails_refl
  | cons e _ ih => exact BI.sep_mono (h ⟨⊤, e, w.forkPost⟩) ih

variable [MaskedUpdate A]

def stepWP (X : Family L A) (q : Query L A) : A :=
  match L.toVal q.expr with
  | some v => shift q.mask q.mask (q.post v)
  | none => all fun s => w.state s -∗ₙ shift q.mask ∅ (
      Connectives.pure (L.Reducible q.expr s) ∧ₙ
      all fun e' => all fun s' => all fun fs =>
        Connectives.pure (L.step q.expr s e' s' fs) →ₙ shift ∅ q.mask
          (w.state s' ∗ₙ X ⟨q.mask, e', q.post⟩ ∗ₙ children w X fs))

theorem step_mono : FP.Mono (stepWP w) := by
  intro X Y h q
  unfold stepWP
  cases L.toVal q.expr with
  | some => exact Complete.refl
  | none =>
    refine BI.forall_mono fun _ => BI.wand_mono_right (MaskedUpdate.mono (BI.and_mono_right ?_))
    refine BI.forall_mono fun e => BI.forall_mono fun _ => BI.forall_mono fun fs => BI.imp_mono_right ?_
    exact MaskedUpdate.mono (BI.sep_mono_right (BI.sep_mono
      (h ⟨q.mask,e,q.post⟩) (children_mono w h fs)))

/-- A resource accompanies the main residual thread and converts its post.
No resource is duplicated for a forked child. -/
inductive PostFrame (L : Language) (A : Type) [BI A] :
    Query L A → Query L A → A → Prop where
  | change {E e P Q R} (h : ∀ v, P v ∗ₙ R ⊢ₙ Q v) :
    PostFrame L A ⟨E,e,P⟩ ⟨E,e,Q⟩ R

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
      refine BI.forall_intro fun s => BI.wand_intro ?_
      rw [BI.sep_assoc.to_eq, (BI.sep_comm (P := R)).to_eq, ← BI.sep_assoc.to_eq]
      refine Complete.trans (BI.sep_mono_left (BI.wand_elim (BI.forall_elim s))) ?_
      refine Complete.trans frame_right (MaskedUpdate.mono ?_)
      refine BI.and_intro (Complete.trans (BI.sep_mono_left BI.and_elim_l) BI.sep_elim_left) ?_
      refine BI.forall_intro fun e' => BI.forall_intro fun s' => BI.forall_intro fun fs =>
        BI.pure_imp_intro fun hs => ?_
      refine Complete.trans (BI.sep_mono_left (Complete.trans (Complete.trans BI.and_elim_r
        (Complete.trans (BI.forall_elim e') (Complete.trans (BI.forall_elim s') (BI.forall_elim fs)))) (BI.pure_imp_elim hs))) ?_
      refine Complete.trans frame_right (MaskedUpdate.mono ?_)
      rw [BI.sep_assoc.to_eq]
      apply BI.sep_mono_right
      rw [BI.sep_assoc.to_eq, (BI.sep_comm (P := children w X fs)).to_eq, ← BI.sep_assoc.to_eq]
      exact BI.sep_mono (h (.change k)) (children_mono w same fs)

end Noel
