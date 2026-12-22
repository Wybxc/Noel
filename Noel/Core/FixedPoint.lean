import Noel.Core.Fiber

/-! External (HOL-style) fixed points in the entailment order.
No index or continuity hypothesis is involved. -/
namespace Noel.FP
open scoped Noel.Logic

variable {I A : Type} [Complete A]

abbrev Below (P Q : I → A) : Prop := Fiber.Below P Q

def Mono (F : (I → A) → I → A) : Prop :=
  ∀ ⦃P Q⦄, Below P Q → Below (F P) (F Q)

/-- The join of all post-fixed families. -/
def greatest (F : (I → A) → I → A) (i : I) : A :=
  OrderOps.join fun p => ∃ X, Below X (F X) ∧ X i = p

/-- The meet of all pre-fixed families. -/
def least (F : (I → A) → I → A) (i : I) : A :=
  OrderOps.meet fun p => ∃ X, Below (F X) X ∧ X i = p

variable {F : (I → A) → I → A} {X : I → A}

theorem coinduct (h : Below X (F X)) : Below X (greatest F) :=
  fun _ => BI.sExists_intro ⟨X, h, rfl⟩

theorem induct (h : Below (F X) X) : Below (least F) X :=
  fun _ => BI.sForall_elim ⟨X, h, rfl⟩

theorem unroll (m : Mono F) : Below (greatest F) (F (greatest F)) := by
  intro i
  apply BI.sExists_elim
  rintro _ ⟨Y, hy, rfl⟩
  exact BI.entails_trans (hy i) (m (coinduct hy) i)

theorem roll (m : Mono F) : Below (F (greatest F)) (greatest F) :=
  coinduct (m (unroll m))

theorem unfoldGreatest (m : Mono F) (i : I) :
    greatest F i ⊣⊢ₙ F (greatest F) i := ⟨unroll m i, roll m i⟩

theorem rollLeast (m : Mono F) : Below (F (least F)) (least F) := by
  intro i
  apply BI.sForall_intro
  rintro _ ⟨Y, hy, rfl⟩
  exact Complete.trans (m (induct hy) i) (hy i)

theorem unfoldLeast (m : Mono F) (i : I) :
    least F i ⊣⊢ₙ F (least F) i :=
  ⟨induct (m (rollLeast m)) i, rollLeast m i⟩

theorem leastBelowGreatest (m : Mono F) : Below (least F) (greatest F) :=
  induct (roll m)

end Noel.FP

namespace Noel.FP
open scoped Noel.Logic

variable {I A : Type} [BI A]

/-- A relation can carry a resource while changing a query. -/
def Carries (K : I → I → A → Prop) (X Y : I → A) : Prop :=
  ∀ ⦃i j R⦄, K i j R → X i ∗ₙ R ⊢ₙ Y j

variable {F : (I → A) → I → A} {K : I → I → A → Prop}

/-- The existential image supplies a post-fixed family. -/
theorem carriesGreatest (m : Mono F)
    (step : ∀ {X Y}, Carries K X Y → Carries K (F X) (F Y)) :
    Carries K (greatest F) (greatest F) := by
  let image : I → A := fun j =>
    someOf fun i => someOf fun R => someOf fun _ : K i j R => greatest F i ∗ₙ R
  have into : Carries K (greatest F) image := by
    intro i j R h
    exact BI.witness i (BI.witness R (BI.witness h Complete.refl))
  have closed : Below image (F image) := by
    intro j
    refine BI.some_elim fun i => BI.some_elim fun R => BI.some_elim fun h => ?_
    exact Complete.trans (BI.sep_left (unroll m i)) (step into h)
  exact fun {_ j _} h => Complete.trans (into h) (coinduct closed j)

/-- The right residual of the same image supplies a pre-fixed family. -/
theorem carriesLeast (m : Mono F)
    (step : ∀ {X Y}, Carries K X Y → Carries K (F X) (F Y)) :
    Carries K (least F) (least F) := by
  let residual : I → A := fun i =>
    all fun j => all fun R => all fun _ : K i j R => R -∗ₙ least F j
  have out : Carries K residual (least F) := by
    intro i j R h
    exact BI.wand_elim (Complete.trans (BI.all_elim j)
      (Complete.trans (BI.all_elim R) (BI.all_elim h)))
  have closed : Below (F residual) residual := by
    intro i
    refine BI.all_intro fun j => BI.all_intro fun R => BI.all_intro fun h => BI.wand_intro ?_
    exact Complete.trans (step out h) (rollLeast m j)
  exact fun {i _ _} h => Complete.trans (BI.sep_left (induct closed i)) (out h)

end Noel.FP
