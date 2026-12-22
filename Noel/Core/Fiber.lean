import Noel.Core.BI.Base

/-! The split family model of fibered separation logic over small types.
A fiber is an ordinary function type. Its instances stay local to this scope. -/
namespace Noel.Fiber
open scoped Noel.Logic
open OrderOps Connectives
variable {Γ Δ Θ A B : Type}

abbrev Pred (Γ A : Type) := Γ → A

def Below [OrderOps A] (P Q : Pred Γ A) : Prop := ∀ x, P x ⊢ₙ Q x

abbrev pull (f : Δ → Γ) (P : Pred Γ A) : Pred Δ A := P ∘ f

theorem pull_id (P : Pred Γ A) : pull id P = P := rfl
theorem pull_comp (f : Δ → Γ) (g : Θ → Δ) (P : Pred Γ A) :
    pull g (pull f P) = pull (f ∘ g) P := rfl

/-- The generic predicate is the identity on the truth-value object. -/
theorem classify (P : Pred Γ A) (f : Γ → A) : pull f (id : A → A) = P ↔ f = P := Iff.rfl

scoped instance order [OrderOps A] : OrderOps (Γ → A) where
  entails := Below
  meet S x := meet fun p => ∃ P, S P ∧ P x = p
  join S x := join fun p => ∃ P, S P ∧ P x = p

scoped instance complete [Complete A] : Complete (Γ → A) where
  refl := fun _ => Complete.refl
  trans := fun h g x => Complete.trans (h x) (g x)
  antisymm := fun h g => funext fun x => Complete.antisymm (h x) (g x)
  meet_spec := by
    intro _ _
    constructor
    · exact fun h P hp x => Complete.trans (h x) (BI.sForall_elim ⟨P,hp,rfl⟩)
    · intro h x
      apply BI.sForall_intro
      rintro _ ⟨P,hp,rfl⟩
      exact h P hp x
  join_spec := by
    intro _ _
    constructor
    · exact fun h P hp x => Complete.trans (BI.sExists_intro ⟨P,hp,rfl⟩) (h x)
    · intro h x
      apply BI.sExists_elim
      rintro _ ⟨P,hp,rfl⟩
      exact h P hp x

scoped instance connectives [Connectives A] : Connectives (Γ → A) where
  emp _ := emp
  pure p _ := Connectives.pure p
  and P Q x := P x ∧ₙ Q x
  or P Q x := P x ∨ₙ Q x
  imp P Q x := P x →ₙ Q x
  sep P Q x := P x ∗ₙ Q x
  wand P Q x := P x -∗ₙ Q x

scoped instance bi [BI A] : BI (Γ → A) where
  pure_spec := ⟨fun h hp _ x => Complete.trans (BI.pure_intro hp) (h x),
    fun h x => BI.pure_spec.mpr fun hp R => h hp (fun _ => R) x⟩
  and_spec := ⟨fun h => ⟨fun x => (BI.and_spec.mp (h x)).1, fun x => (BI.and_spec.mp (h x)).2⟩,
    fun h x => BI.and_intro (h.1 x) (h.2 x)⟩
  or_spec := ⟨fun h => ⟨fun x => (BI.or_spec.mp (h x)).1, fun x => (BI.or_spec.mp (h x)).2⟩,
    fun h x => BI.or_elim (h.1 x) (h.2 x)⟩
  imp_adj := ⟨fun h x => BI.imp_intro (h x), fun h x => BI.imp_elim (h x)⟩
  unit := funext fun _ => BI.unit
  comm := funext fun _ => BI.comm
  assoc := funext fun _ => BI.assoc
  wand_adj := ⟨fun h x => BI.wand_intro (h x), fun h x => BI.wand_elim (h x)⟩

theorem pull_mono [OrderOps A] (f : Δ → Γ) {P Q : Pred Γ A} (h : Below P Q) :
    Below (pull f P) (pull f Q) := fun x => h (f x)

/-- This one equation covers every binary connective, including both residuals. -/
theorem pull_binary (f : Δ → Γ) (op : A → A → A) (P Q : Pred Γ A) :
    pull f (fun x => op (P x) (Q x)) = fun y => op (pull f P y) (pull f Q y) := rfl

theorem pull_const (f : Δ → Γ) (a : A) : pull f (fun _ => a) = fun _ => a := rfl

theorem pull_sep [Connectives A] (f : Δ → Γ) (P Q : Pred Γ A) :
    pull f (P ∗ₙ Q) = (pull f P ∗ₙ pull f Q) := rfl

theorem pull_wand [Connectives A] (f : Δ → Γ) (P Q : Pred Γ A) :
    pull f (P -∗ₙ Q) = (pull f P -∗ₙ pull f Q) := rfl

section Quantification
variable [Complete A]

def existsF (P : Pred (Γ × B) A) : Pred Γ A := fun x => someOf fun y => P (x,y)
def forallF (P : Pred (Γ × B) A) : Pred Γ A := fun x => all fun y => P (x,y)

/-- Left adjoint to substitution along the diagonal, with equality as the witness. -/
def equalF (P : Pred (Γ × B) A) : Pred ((Γ × B) × B) A :=
  fun z => someOf fun _ : z.1.2 = z.2 => P z.1

def diagonal (x : Γ × B) := (x,x.2)
def extend (f : Δ → Γ) (x : Δ × B) := (f x.1,x.2)

theorem exists_adj (P : Pred (Γ × B) A) (Q : Pred Γ A) :
    Below (existsF P) Q ↔ Below P (pull Prod.fst Q) :=
  ⟨fun h z => Complete.trans (BI.some_intro (F := fun y => P (z.1,y)) z.2) (h z.1),
    fun h x => BI.some_elim fun y => h (x,y)⟩

theorem forall_adj (P : Pred Γ A) (Q : Pred (Γ × B) A) :
    Below (pull Prod.fst P) Q ↔ Below P (forallF Q) :=
  ⟨fun h x => BI.all_intro fun y => h (x,y),
    fun h z => Complete.trans (h z.1) (BI.all_elim z.2)⟩

theorem forall_mono {P Q : Pred (Γ × B) A} (h : P ⊢ₙ Q) : forallF P ⊢ₙ forallF Q :=
  (forall_adj _ _).mp (Complete.trans
    ((forall_adj (forallF P) P).mpr (fun _ => Complete.refl)) h)

theorem exists_mono {P Q : Pred (Γ × B) A} (h : P ⊢ₙ Q) : existsF P ⊢ₙ existsF Q :=
  (exists_adj _ _).mpr (Complete.trans h
    ((exists_adj Q (existsF Q)).mp (fun _ => Complete.refl)))

theorem equal_adj (P : Pred (Γ × B) A) (Q : Pred ((Γ × B) × B) A) :
    Below (equalF P) Q ↔ Below P (pull diagonal Q) := by
  refine ⟨fun h x => Complete.trans (BI.some_intro (F := fun _ : x.2 = x.2 => P x) rfl) (h (diagonal x)), ?_⟩
  rintro h ⟨⟨x,y⟩,z⟩
  apply BI.some_elim
  intro e
  change y = z at e
  subst z
  exact h (x,y)

theorem exists_bc (f : Δ → Γ) (P : Pred (Γ × B) A) :
    pull f (existsF P) = existsF (pull (extend f) P) := rfl
theorem forall_bc (f : Δ → Γ) (P : Pred (Γ × B) A) :
    pull f (forallF P) = forallF (pull (extend f) P) := rfl
theorem equal_bc (f : Δ → Γ) (P : Pred (Γ × B) A) :
    pull (extend (extend f)) (equalF P) = equalF (pull (extend f) P) := rfl

/-- A single join keeps the witness and its graph equation together. -/
def existsAlong (f : Δ → Γ) (P : Pred Δ A) : Pred Γ A :=
  fun y => join fun a => ∃ x, f x = y ∧ P x = a

/-- Factor direct image through equality and existential projection. -/
theorem existsAlong_graph (f : Δ → Γ) (P : Pred Δ A) :
    existsAlong f P =
      existsF (pull (fun z : Γ × Δ => ((z.2, f z.2), z.1)) (equalF (pull Prod.fst P))) := by
  funext y
  change join (fun a => ∃ x, f x = y ∧ P x = a) = someOf (fun x => someOf fun _ : f x = y => P x)
  apply Complete.antisymm
  · apply BI.sExists_elim
    rintro _ ⟨x,h,rfl⟩
    exact Complete.trans (BI.some_intro (F := fun _ : f x = y => P x) h)
      (BI.some_intro (F := fun t => someOf fun _ : f t = y => P t) x)
  · exact BI.some_elim fun x => BI.some_elim fun h => BI.sExists_intro ⟨x,h,rfl⟩

/-- The right adjoint uses a meet over all witnesses for the graph equation. -/
def forallAlong (f : Δ → Γ) (P : Pred Δ A) : Pred Γ A :=
  forallF fun z : Γ × Δ => all fun _ : f z.2 = z.1 => P z.2

theorem existsAlong_adj (f : Δ → Γ) (P : Pred Δ A) (Q : Pred Γ A) :
    Below (existsAlong f P) Q ↔ Below P (pull f Q) := by
  rw [existsAlong_graph, exists_adj]
  constructor
  · intro h x
    exact Complete.trans (BI.some_intro (F := fun _ : f x = f x => P x) rfl) (h (f x,x))
  · rintro h ⟨y,x⟩
    refine BI.some_elim fun e => ?_
    change f x = y at e
    subst y
    exact h x

theorem forallAlong_adj (f : Δ → Γ) (P : Pred Γ A) (Q : Pred Δ A) :
    Below (pull f P) Q ↔ Below P (forallAlong f Q) := by
  unfold forallAlong
  rw [← forall_adj]
  constructor
  · rintro h ⟨y,x⟩
    refine BI.all_intro fun e => ?_
    change f x = y at e
    subst y
    exact h x
  · intro h x
    exact Complete.trans (h (f x,x)) (BI.all_elim (F := fun _ : f x = f x => Q x) rfl)

end Quantification
end Noel.Fiber

namespace Noel.Frame
open scoped Noel.Logic
open Connectives

variable {B A : Type} [BI A]

/-- A predicate transformer at a fixed computation. -/
abbrev Transformer (B A : Type) := Fiber.Pred B A → A

def add (P : B → A) (R : A) : B → A := fun v => P v ∗ₙ R

def Strong (W : Transformer B A) := ∀ P R, W P ∗ₙ R ⊢ₙ W (add P R)
def Refines (V W : Transformer B A) := ∀ P, V P ⊢ₙ W P

def core (W : Transformer B A) : Transformer B A :=
  fun P => all fun R => R -∗ₙ W (add P R)

theorem useFrame (W : Transformer B A) (P : B → A) (R : A) :
    core W P ∗ₙ R ⊢ₙ W (add P R) :=
  BI.wand_elim (BI.all_elim R)

theorem refines (W : Transformer B A) : Refines (core W) W := by
  intro P
  have h := useFrame W P emp
  have e : add P emp = P := funext fun _ => BI.comm.trans BI.unit
  rw [e] at h
  exact Complete.trans BI.sep_emp.mpr h

theorem strong (W : Transformer B A) : Strong (core W) := by
  intro P R
  refine BI.all_intro fun S => BI.wand_intro ?_
  have e : add (add P R) S = add P (R ∗ₙ S) := funext fun _ => BI.assoc
  rw [BI.assoc, e]
  exact useFrame W P (R ∗ₙ S)

/-- The greatest frame-preserving refinement, in the pointwise entailment order. -/
theorem universal {V W : Transformer B A} (h : Strong V) :
    Refines V W ↔ Refines V (core W) :=
  ⟨fun le P => BI.all_intro fun R => BI.wand_intro (Complete.trans (h P R) (le _)),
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
