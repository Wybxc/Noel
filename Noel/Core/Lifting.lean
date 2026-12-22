import Noel.Core.FixedPoint

/-! Predicate lifting over a family of computations. A context selects the
computation, its parameters and the postcondition. Recursion ranges over the
complete set of internal queries for each parameter. -/
namespace Noel.Fiber
open scoped Noel.Logic
open Connectives

/-- A natural predicate transformer with a linear postcondition rule.
Language-specific return and sequencing laws concern the chosen computations. -/
structure Lifting (C B A : Type) [BI A] where
  run {Γ : Type} : (Γ → C) → Pred (Γ × B) A → Pred Γ A
  subst {Γ Δ : Type} (f : Δ → Γ) (c : Γ → C) (P : Pred (Γ × B) A) :
    pull f (run c P) = run (c ∘ f) (pull (extend f) P)
  transport {Γ : Type} (c : Γ → C) {P Q : Pred (Γ × B) A} {R : Pred Γ A} :
    (P ∗ₙ pull Prod.fst R ⊢ₙ Q) → run c P ∗ₙ R ⊢ₙ run c Q

variable {C B A I Γ Δ : Type} [BI A]

namespace Lifting
variable (W : Lifting C B A)

/-- Evaluation in an empty context has exactly the familiar client type. -/
def eval (c : C) (P : B → A) : A :=
  W.run (fun _ : Unit => c) (pull Prod.snd P) ()

theorem point (c : Γ → C) (P : Pred (Γ × B) A) (x : Γ) :
    W.run c P x = W.eval (c x) (fun v => P (x,v)) :=
  congrFun (W.subst (fun _ : Unit => x) c P) ()

theorem mono (c : Γ → C) {P Q : Pred (Γ × B) A} (h : P ⊢ₙ Q) :
    W.run c P ⊢ₙ W.run c Q :=
  Complete.trans BI.sep_emp.mpr (W.transport c (R := emp)
    (Complete.trans BI.sep_emp.mp h))

theorem frame (c : Γ → C) (P : Pred (Γ × B) A) (R : Pred Γ A) :
    W.run c P ∗ₙ R ⊢ₙ W.run c (P ∗ₙ pull Prod.fst R) :=
  W.transport c Complete.refl

theorem eval_transport (c : C) {P Q : B → A} {R : A} (h : ∀ v, P v ∗ₙ R ⊢ₙ Q v) :
    W.eval c P ∗ₙ R ⊢ₙ W.eval c Q :=
  W.transport (fun _ : Unit => c) (P := pull Prod.snd P) (Q := pull Prod.snd Q)
    (R := fun _ => R) (fun z => h z.2) ()

theorem strong (c : C) : Frame.Strong (W.eval c) :=
  fun _ _ => W.eval_transport c (fun _ => Complete.refl)

theorem core (c : C) : Frame.core (W.eval c) = W.eval c :=
  (Frame.fixed_iff _).mpr (W.strong c)

end Lifting

/-- Recursive equation from which both extremal liftings are derived.
The entrance query contains the user's postcondition. The relation describes
which change of query a linear resource can justify through one step. -/
structure Equation (C B I A : Type) [BI A] where
  step : C → Pred I A → Pred I A
  enter : C → (B → A) → I
  mono : ∀ c, FP.Mono (step c)
  relate : I → I → A → Prop
  initial (c : C) {P Q : B → A} {R : A} :
    (∀ v, P v ∗ₙ R ⊢ₙ Q v) → relate (enter c P) (enter c Q) R
  preserve (c : C) {X Y : Pred I A} :
    FP.Carries relate X Y → FP.Carries relate (step c X) (step c Y)

namespace Equation
variable (D : Equation C B I A) (k : FP.Kind)

/-- Solve in the whole fiber over Γ × I, then pull back along the entrance. -/
def interpret (c : Γ → C) (P : Pred (Γ × B) A) : Pred Γ A :=
  pull (fun x => (x, D.enter (c x) (fun v => P (x,v)))) (FP.solve k (FP.over (D.step ∘ c)))

theorem interpret_subst (f : Δ → Γ) (c : Γ → C) (P : Pred (Γ × B) A) :
    pull f (D.interpret k c P) = D.interpret k (c ∘ f) (pull (extend f) P) :=
  congrArg (pull (fun y => (y, D.enter (c (f y)) (fun v => P (f y,v)))))
    (FP.over_subst k (F := D.step ∘ c) (fun x => D.mono (c x)) f)

/-- The projection theorem is a change of base along the chosen parameter. -/
theorem interpret_at (c : Γ → C) (P : Pred (Γ × B) A) (x : Γ) :
    D.interpret k c P x =
      FP.solve k (D.step (c x)) (D.enter (c x) (fun v => P (x,v))) :=
  congrFun (FP.over_at k (F := D.step ∘ c) (fun y => D.mono (c y)) x)
    (D.enter (c x) (fun v => P (x,v)))

theorem carries (c : C) :
    FP.Carries D.relate (FP.solve k (D.step c)) (FP.solve k (D.step c)) := by
  cases k
  · exact FP.carriesLeast (D.mono c) (D.preserve c)
  · exact FP.carriesGreatest (D.mono c) (D.preserve c)

def lifting : Lifting C B A where
  run := D.interpret k
  subst := D.interpret_subst k
  transport := by
    intro Γ c P Q R h x
    change (D.interpret k c P x ∗ₙ R x) ⊢ₙ D.interpret k c Q x
    rw [interpret_at, interpret_at]
    exact D.carries k (c x) (D.initial (c x) (fun v => h (x,v)))

theorem eval_eq (c : C) (P : B → A) :
    (D.lifting k).eval c P = FP.solve k (D.step c) (D.enter c P) :=
  D.interpret_at k (fun _ : Unit => c) (pull Prod.snd P) ()

end Equation
end Noel.Fiber
