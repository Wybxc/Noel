import Noel.Core.Fiber

/-! External (HOL-style) fixed points in the entailment order.
No index or continuity hypothesis is involved. -/
namespace Noel.FP
open scoped Noel.Logic Noel.Fiber

variable {I A : Type} [Complete A]

abbrev Below (P Q : I → A) : Prop := Fiber.Below P Q

def Mono (F : (I → A) → I → A) : Prop :=
  ∀ ⦃P Q⦄, Below P Q → Below (F P) (F Q)

/-- Both extrema live in the complete fiber over the recursion indices. -/
def greatest (F : (I → A) → I → A) : I → A :=
  OrderOps.join (PROP := Fiber.Pred I A) fun X => Below X (F X)

def least (F : (I → A) → I → A) : I → A :=
  OrderOps.meet (PROP := Fiber.Pred I A) fun X => Below (F X) X

variable {F : (I → A) → I → A} {X : I → A}

theorem coinduct (h : Below X (F X)) : Below X (greatest F) :=
  BI.sExists_intro (PROP := Fiber.Pred I A) (Ψ := fun Y => Below Y (F Y)) h

theorem induct (h : Below (F X) X) : Below (least F) X :=
  BI.sForall_elim (PROP := Fiber.Pred I A) (Ψ := fun Y => Below (F Y) Y) h

theorem unroll (m : Mono F) : Below (greatest F) (F (greatest F)) := by
  apply BI.sExists_elim (PROP := Fiber.Pred I A) (Φ := fun Y => Below Y (F Y))
  exact fun _ hy i => Complete.trans (hy i) (m (coinduct hy) i)

theorem roll (m : Mono F) : Below (F (greatest F)) (greatest F) :=
  coinduct (m (unroll m))

theorem unfoldGreatest (m : Mono F) (i : I) :
    greatest F i ⊣⊢ₙ F (greatest F) i := ⟨unroll m i, roll m i⟩

theorem rollLeast (m : Mono F) : Below (F (least F)) (least F) := by
  apply BI.sForall_intro (PROP := Fiber.Pred I A) (Ψ := fun Y => Below (F Y) Y)
  exact fun _ hy i => Complete.trans (m (induct hy) i) (hy i)

theorem unfoldLeast (m : Mono F) (i : I) :
    least F i ⊣⊢ₙ F (least F) i :=
  ⟨induct (m (rollLeast m)) i, rollLeast m i⟩

theorem leastBelowGreatest (m : Mono F) : Below (least F) (greatest F) :=
  induct (roll m)

section Substitution
open Fiber

variable {J : Type} {G : (J → A) → J → A}

/-- Substitution must respect the entire recursive equation. Monotonicity alone
does not imply this square. Neither injectivity nor surjectivity is required. -/
def Commutes (f : J → I) (F : (I → A) → I → A) (G : (J → A) → J → A) :=
  ∀ X, pull f (F X) = G (pull f X)

theorem greatest_pull (f : J → I) (m : Mono F) (n : Mono G) (h : Commutes f F G) :
    pull f (greatest F) = greatest G := by
  apply Complete.antisymm
  · apply coinduct
    rw [← h]
    exact pull_mono f (unroll m)
  · apply (existsAlong_adj f _ _).mp
    apply coinduct
    apply (existsAlong_adj f _ _).mpr
    rw [h]
    have unit := (existsAlong_adj f (greatest G) (existsAlong f (greatest G))).mp
      (fun _ => Complete.refl)
    exact fun j => Complete.trans (unroll n j) (n unit j)

theorem least_pull (f : J → I) (m : Mono F) (n : Mono G) (h : Commutes f F G) :
    pull f (least F) = least G := by
  apply Complete.antisymm
  · apply (forallAlong_adj f _ _).mpr
    apply induct
    apply (forallAlong_adj f _ _).mp
    rw [h]
    have counit := (forallAlong_adj f (forallAlong f (least G)) (least G)).mpr
      (fun _ => Complete.refl)
    exact fun j => Complete.trans (n counit j) (rollLeast n j)
  · apply induct
    rw [← h]
    exact pull_mono f (rollLeast m)

end Substitution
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
    exact BI.exists_intro_trans i (BI.exists_intro_trans R (BI.exists_intro_trans h Complete.refl))
  have closed : Below image (F image) := by
    intro j
    refine BI.exists_elim fun i => BI.exists_elim fun R => BI.exists_elim fun h => ?_
    exact Complete.trans (BI.sep_mono_left (unroll m i)) (step into h)
  exact fun {_ j _} h => Complete.trans (into h) (coinduct closed j)

/-- The right residual of the same image supplies a pre-fixed family. -/
theorem carriesLeast (m : Mono F)
    (step : ∀ {X Y}, Carries K X Y → Carries K (F X) (F Y)) :
    Carries K (least F) (least F) := by
  let residual : I → A := fun i =>
    all fun j => all fun R => all fun _ : K i j R => R -∗ₙ least F j
  have out : Carries K residual (least F) := by
    intro i j R h
    exact BI.wand_elim (Complete.trans (BI.forall_elim j)
      (Complete.trans (BI.forall_elim R) (BI.forall_elim h)))
  have closed : Below (F residual) residual := by
    intro i
    refine BI.forall_intro fun j => BI.forall_intro fun R => BI.forall_intro fun h => BI.wand_intro ?_
    exact Complete.trans (step out h) (rollLeast m j)
  exact fun {i _ _} h => Complete.trans (BI.sep_mono_left (induct closed i)) (out h)

end Noel.FP

namespace Noel.FP
open Fiber

variable {A I J Γ Δ : Type} [Complete A]

/-- Select an extremum without changing the recursive equation. -/
inductive Kind where
  | mu
  | nu

def solve (k : Kind) (F : (I → A) → I → A) : I → A :=
  match k with
  | .mu => least F
  | .nu => greatest F

theorem solve_unfold (k : Kind) {F : (I → A) → I → A} (m : Mono F) (i : I) :
    Equivalent (solve k F i) (F (solve k F) i) := by
  cases k
  · exact unfoldLeast m i
  · exact unfoldGreatest m i

theorem solve_pull (k : Kind) {F : (I → A) → I → A} {G : (J → A) → J → A}
    (f : J → I) (m : Mono F) (n : Mono G) (h : Commutes f F G) :
    pull f (solve k F) = solve k G := by
  cases k
  · exact least_pull f m n h
  · exact greatest_pull f m n h

/-- Γ is the parameter context. I contains all recursive states of one system.
A transition may change i freely but cannot consult another parameter. -/
def over (F : Γ → (I → A) → I → A) (X : Pred (Γ × I) A) : Pred (Γ × I) A :=
  fun z => F z.1 (pull (Prod.mk z.1) X) z.2

theorem over_mono {F : Γ → (I → A) → I → A} (m : ∀ x, Mono (F x)) :
    Mono (over F) := fun {_ _} h z => m z.1 (pull_mono (Prod.mk z.1) h) z.2

theorem over_subst (k : Kind) {F : Γ → (I → A) → I → A} (m : ∀ x, Mono (F x))
    (f : Δ → Γ) : pull (extend f) (solve k (over F)) = solve k (over (F ∘ f)) :=
  solve_pull k (extend f) (over_mono m) (over_mono (fun x => m (f x))) (fun _ => rfl)

theorem over_at (k : Kind) {F : Γ → (I → A) → I → A} (m : ∀ x, Mono (F x))
    (x : Γ) : pull (Prod.mk x) (solve k (over F)) = solve k (F x) :=
  solve_pull k (Prod.mk x) (over_mono m) (m x) (fun _ => rfl)

end Noel.FP
