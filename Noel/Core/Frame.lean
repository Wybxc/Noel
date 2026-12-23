import Noel.Core.Fiber

/-! The largest frame-preserving refinement of a predicate transformer,
and how to apply a transformer when its parameters vary with the context. -/
namespace Noel.Frame
open scoped Noel.Logic
open Connectives

variable {B A : Type} [BI A]

/-- A predicate transformer at a fixed computation. -/
abbrev Transformer (B A : Type) := (B → A) → A

def add (P : B → A) (R : A) : B → A := fun v => P v ∗ₙ R

def Strong (W : Transformer B A) := ∀ P R, W P ∗ₙ R ⊢ₙ W (add P R)
def Refines (V W : Transformer B A) := ∀ P, V P ⊢ₙ W P

def core (W : Transformer B A) : Transformer B A :=
  fun P => all fun R => R -∗ₙ W (add P R)

theorem useFrame (W : Transformer B A) (P : B → A) (R : A) :
    core W P ∗ₙ R ⊢ₙ W (add P R) :=
  BI.wand_elim (BI.forall_elim R)

theorem refines (W : Transformer B A) : Refines (core W) W := by
  intro P
  have h := useFrame W P emp
  have e : add P emp = P := funext fun _ => BI.sep_emp.to_eq
  rw [e] at h
  exact Complete.trans BI.sep_emp.mpr h

theorem strong (W : Transformer B A) : Strong (core W) := by
  intro P R
  refine BI.forall_intro fun S => BI.wand_intro ?_
  have e : add (add P R) S = add P (R ∗ₙ S) := funext fun _ => BI.sep_assoc.to_eq
  rw [BI.sep_assoc.to_eq, e]
  exact useFrame W P (R ∗ₙ S)

/-- The greatest frame-preserving refinement, in the pointwise entailment order. -/
theorem universal {V W : Transformer B A} (h : Strong V) :
    Refines V W ↔ Refines V (core W) :=
  ⟨fun le P => BI.forall_intro fun R => BI.wand_intro (Complete.trans (h P R) (le _)),
    fun le P => Complete.trans (le P) (refines W P)⟩

theorem fixed_iff (W : Transformer B A) : core W = W ↔ Strong W := by
  constructor
  · intro e
    exact e ▸ strong W
  · intro h
    have le := (universal (W := W) h).mp (fun _ => Complete.refl)
    exact funext fun P => Complete.antisymm (refines W P) (le P)

theorem idempotent (W : Transformer B A) : core (core W) = core W :=
  (fixed_iff _).mpr (strong W)

end Noel.Frame

namespace Noel.Frame
open scoped Noel.Logic Noel.Fiber
open Fiber

variable {Γ Δ B A : Type}

/-- A computation and its postcondition may both mention the local context. -/
def inContext (W : Γ → Transformer B A) (P : Pred (Γ × B) A) : Pred Γ A :=
  fun x => W x (fun b => P (x,b))

theorem subst (W : Γ → Transformer B A) (f : Δ → Γ) (P : Pred (Γ × B) A) :
    pull f (inContext W P) = inContext (W ∘ f) (pull (extend f) P) := rfl

/-- A frame may mention a parameter but cannot depend on the returned value. -/
theorem contextual_frame [BI A] (W : Γ → Transformer B A) (h : ∀ x, Strong (W x))
    (P : Pred (Γ × B) A) (R : Pred Γ A) :
    Below (inContext W P ∗ₙ R) (inContext W (P ∗ₙ pull Prod.fst R)) :=
  fun x => h x (fun b => P (x,b)) (R x)

end Noel.Frame
