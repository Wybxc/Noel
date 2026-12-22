import Noel.Core.FixedPoint
import Noel.Program.Language
import Noel.Core.Mask

/-! A single open WP. The language describes the actual steps.
Clients supply unknown behavior as arbitrary BI assumptions. -/
namespace Noel
open Iris.Std Connectives MaskedUpdate
open scoped Noel.Logic

structure World (L : Language) (A : Type) where
  state : Fiber.Pred L.State A
  forkPost : Fiber.Pred L.Val A

structure Query (L : Language) (A : Type) where
  mask : CoPset
  expr : L.Expr
  post : Fiber.Pred L.Val A

abbrev Family (L : Language) (A : Type) := Fiber.Pred (Query L A) A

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

def wp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) : A :=
  FP.greatest (stepWP w) ⟨E, e, Φ⟩

/-- Only positive occurrences of the recursive family, including child threads. -/
theorem step_mono : FP.Mono (stepWP w) := by
  intro X Y h q
  unfold stepWP
  cases L.toVal q.expr with
  | some => exact BI.entails_refl
  | none =>
    refine BI.all_mono fun s => BI.wand_right (MaskedUpdate.mono (BI.and_right ?_))
    refine BI.all_mono fun e => BI.all_mono fun t => BI.all_mono fun fs => ?_
    exact BI.imp_right (MaskedUpdate.mono (BI.sep_right
      (BI.sep_mono (h ⟨q.mask, e, q.post⟩) (children_mono w h fs))))

theorem wp_unfold (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    wp w E e Φ ⊣⊢ₙ stepWP w (FP.greatest (stepWP w)) ⟨E, e, Φ⟩ :=
  FP.unfoldGreatest (step_mono w) _

theorem wp_value (E : CoPset) (v : L.Val) (Φ : L.Val → A) :
    wp w E (L.ofVal v) Φ ⊣⊢ₙ shift E E (Φ v) := by
  rw [BI.equiv_iff.mpr (wp_unfold w E (L.ofVal v) Φ)]
  simp only [stepWP, L.to_of]
  exact ⟨BI.entails_refl, BI.entails_refl⟩

/-- Strong termination uses the same one-step obligations for main and child threads. -/
def twp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) : A :=
  FP.least (stepWP w) ⟨E, e, Φ⟩

theorem twp_unfold (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    twp w E e Φ ⊣⊢ₙ stepWP w (FP.least (stepWP w)) ⟨E, e, Φ⟩ :=
  FP.unfoldLeast (step_mono w) _

theorem twp_value (E : CoPset) (v : L.Val) (Φ : L.Val → A) :
    twp w E (L.ofVal v) Φ ⊣⊢ₙ shift E E (Φ v) := by
  rw [BI.equiv_iff.mpr (twp_unfold w E (L.ofVal v) Φ)]
  simp only [stepWP, L.to_of]
  exact ⟨BI.entails_refl, BI.entails_refl⟩

theorem twp_implies_wp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    twp w E e Φ ⊢ₙ wp w E e Φ :=
  FP.leastBelowGreatest (step_mono w) _

/-- Open terms have ordinary contextual substitution, including in the postcondition. -/
def contextual {Γ : Type} (E : Γ → CoPset) (e : Γ → L.Expr)
    (Φ : Fiber.Pred (Γ × L.Val) A) : Fiber.Pred Γ A :=
  Frame.inContext (fun x => wp w (E x) (e x)) Φ

theorem wp_subst {Γ Δ : Type} (f : Δ → Γ) (E : Γ → CoPset) (e : Γ → L.Expr)
    (Φ : Fiber.Pred (Γ × L.Val) A) :
    Fiber.pull f (contextual w E e Φ) =
      contextual w (E ∘ f) (e ∘ f) (Fiber.pull (Fiber.extend f) Φ) :=
  Frame.subst (fun x => wp w (E x) (e x)) f Φ

end Noel
