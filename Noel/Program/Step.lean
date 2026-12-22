import Noel.Core.Lifting
import Noel.Program.Language
import Noel.Core.Mask

/-! The one-step operator is a predicate over all queries. Quantification
extends the logical context. Each update acts in that extended context. -/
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

namespace Step
open scoped Noel.Fiber

/-- Query, initial state, residual expression, final state and fork list. -/
abbrev Edge (L : Language) (A : Type) :=
  (((Query L A × L.State) × L.Expr) × L.State) × List L.Expr

def restore (X : Family L A) : Fiber.Pred (Edge L A) A :=
  (Fiber.masked A).run (fun _ => ∅) (fun ⟨⟨⟨⟨q,_⟩,_⟩,_⟩,_⟩ => q.mask)
    (fun ⟨⟨⟨⟨q,_⟩,e'⟩,s'⟩,fs⟩ =>
      w.state s' ∗ₙ X ⟨q.mask,e',q.post⟩ ∗ₙ children w X fs)

def occurs : Fiber.Pred (Edge L A) A :=
  fun ⟨⟨⟨⟨q,s⟩,e'⟩,s'⟩,fs⟩ => Connectives.pure (L.step q.expr s e' s' fs)

def moving (X : Family L A) : Family L A :=
  Fiber.forallF (Fiber.pull Prod.snd w.state -∗ₙ
    (Fiber.masked A).run (fun z => z.1.mask) (fun _ => ∅)
      ((fun z => Connectives.pure (L.Reducible z.1.expr z.2)) ∧ₙ
        Fiber.forallF (Fiber.forallF (Fiber.forallF (occurs →ₙ restore w X)))))

theorem moving_mono {X Y : Family L A} (h : FP.Below X Y) :
    moving w X ⊢ₙ moving w Y := by
  unfold moving
  refine Fiber.forall_mono (BI.wand_right ((Fiber.masked A).mono (BI.and_right ?_)))
  refine Fiber.forall_mono (Fiber.forall_mono (Fiber.forall_mono (BI.imp_right ?_)))
  unfold restore
  apply (Fiber.masked A).mono
  rintro ⟨⟨⟨⟨q,_⟩,e'⟩,_⟩,fs⟩
  exact BI.sep_right (BI.sep_mono (h ⟨q.mask,e',q.post⟩) (children_mono w h fs))

end Step

def stepWP (X : Family L A) : Family L A := fun q =>
  match L.toVal q.expr with
  | some v => (Fiber.masked A).run Query.mask Query.mask (fun a => a.post v) q
  | none => Step.moving w X q

/-- Computation at one query gives the familiar small-step clause by reduction. -/
theorem stepWP_eq (X : Family L A) (q : Query L A) :
    stepWP w X q =
  match L.toVal q.expr with
  | some v => shift q.mask q.mask (q.post v)
  | none => all fun s => w.state s -∗ₙ shift q.mask ∅ (
      Connectives.pure (L.Reducible q.expr s) ∧ₙ
      all fun e' => all fun s' => all fun fs =>
        Connectives.pure (L.step q.expr s e' s' fs) →ₙ shift ∅ q.mask
          (w.state s' ∗ₙ X ⟨q.mask, e', q.post⟩ ∗ₙ children w X fs)) := rfl

theorem step_mono : FP.Mono (stepWP w) := by
  intro X Y h q
  unfold stepWP
  cases L.toVal q.expr with
  | some => exact Complete.refl
  | none => exact Step.moving_mono w h q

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
    simp only [stepWP_eq]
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

end Noel
