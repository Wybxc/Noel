import LaterFree.Core.FixedPoint
import LaterFree.Program.Language
import Iris.BI.Updates

/-! A single open WP. The language describes the actual steps.
Clients supply unknown behavior as arbitrary BI assumptions. -/
namespace LaterFree
open Iris Iris.Std Iris.BI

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
  fs.foldr (fun e rest => iprop(X ⟨⊤, e, w.forkPost⟩ ∗ rest)) BIBase.emp

theorem children_mono {X Y : Family L A} (h : FP.Below X Y) (fs : List L.Expr) :
    children w X fs ⊢ children w Y fs := by
  induction fs with
  | nil => exact BI.entails_refl
  | cons e _ ih => exact BI.sep_mono (h ⟨⊤, e, w.forkPost⟩) ih

variable [BIFUpdate A]

def stepWP (X : Family L A) (q : Query L A) : A :=
  match L.toVal q.expr with
  | some v => iprop(|={q.mask}=> q.post v)
  | none => iprop(∀ s, w.state s -∗ |={q.mask,∅}=>
      ⌜L.Reducible q.expr s⌝ ∗
      ∀ e' s' fs, ⌜L.step q.expr s e' s' fs⌝ -∗ |={∅,q.mask}=>
        w.state s' ∗ X ⟨q.mask, e', q.post⟩ ∗ children w X fs)

def wp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) : A :=
  FP.greatest (stepWP w) ⟨E, e, Φ⟩

/-- Only positive occurrences of the recursive family, including child threads. -/
theorem step_mono : FP.Mono (stepWP w) := by
  intro X Y h q
  unfold stepWP
  cases L.toVal q.expr with
  | some => exact BI.entails_refl
  | none =>
    refine forall_mono fun s => wand_mono_right (fupd_mono (sep_mono_right ?_))
    refine forall_mono fun e => forall_mono fun t => forall_mono fun fs => ?_
    exact wand_mono_right (fupd_mono (sep_mono_right
      (BI.sep_mono (h ⟨q.mask, e, q.post⟩) (children_mono w h fs))))

theorem wp_unfold (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    wp w E e Φ ⊣⊢ stepWP w (FP.greatest (stepWP w)) ⟨E, e, Φ⟩ :=
  FP.unfoldGreatest (step_mono w) _

theorem wp_value (E : CoPset) (v : L.Val) (Φ : L.Val → A) :
    wp w E (L.ofVal v) Φ ⊣⊢ |={E}=> Φ v := by
  rw [BI.equiv_iff.mpr (wp_unfold w E (L.ofVal v) Φ)]
  simp only [stepWP, L.to_of]
  exact ⟨BI.entails_refl, BI.entails_refl⟩

end LaterFree
