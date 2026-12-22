import Noel.Program.Step

/-! Both public WPs specialize the same indexed predicate lifting at Unit. -/
namespace Noel
open Iris.Std Connectives MaskedUpdate
open scoped Noel.Logic

/-- The world, mask and expression can all depend on the logical context. -/
structure Computation (L : Language) (A : Type) where
  world : World L A
  mask : CoPset
  expr : L.Expr

def equation (L : Language) (A : Type) [BI A] [MaskedUpdate A] :
    Fiber.Equation (Computation L A) L.Val (Query L A) A where
  step c := stepWP c.world
  enter c P := ⟨c.mask, c.expr, P⟩
  mono c := step_mono c.world
  relate := PostFrame L A
  initial _ := fun h => .change h
  preserve c := step_post_frame c.world

def programLift (k : FP.Kind) (L : Language) (A : Type) [BI A] [MaskedUpdate A] :
    Fiber.Lifting (Computation L A) L.Val A :=
  (equation L A).lifting k

variable {L : Language} {A : Type} [BI A] [MaskedUpdate A] (w : World L A)

def wp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) : A :=
  (programLift .nu L A).eval ⟨w,E,e⟩ Φ

/-- Total correctness uses the same one-step obligations for main and child threads. -/
def twp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) : A :=
  (programLift .mu L A).eval ⟨w,E,e⟩ Φ

theorem wp_eq (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    wp w E e Φ = FP.greatest (stepWP w) ⟨E,e,Φ⟩ :=
  (equation L A).eval_eq .nu ⟨w,E,e⟩ Φ

theorem twp_eq (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    twp w E e Φ = FP.least (stepWP w) ⟨E,e,Φ⟩ :=
  (equation L A).eval_eq .mu ⟨w,E,e⟩ Φ

theorem wp_unfold (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    wp w E e Φ ⊣⊢ₙ stepWP w (FP.greatest (stepWP w)) ⟨E, e, Φ⟩ := by
  rw [wp_eq]
  exact FP.unfoldGreatest (step_mono w) _

theorem wp_value (E : CoPset) (v : L.Val) (Φ : L.Val → A) :
    wp w E (L.ofVal v) Φ ⊣⊢ₙ shift E E (Φ v) := by
  rw [BI.equiv_iff.mpr (wp_unfold w E (L.ofVal v) Φ)]
  simp only [stepWP_eq, L.to_of]
  exact ⟨BI.entails_refl, BI.entails_refl⟩

theorem twp_unfold (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    twp w E e Φ ⊣⊢ₙ stepWP w (FP.least (stepWP w)) ⟨E, e, Φ⟩ := by
  rw [twp_eq]
  exact FP.unfoldLeast (step_mono w) _

theorem twp_value (E : CoPset) (v : L.Val) (Φ : L.Val → A) :
    twp w E (L.ofVal v) Φ ⊣⊢ₙ shift E E (Φ v) := by
  rw [BI.equiv_iff.mpr (twp_unfold w E (L.ofVal v) Φ)]
  simp only [stepWP_eq, L.to_of]
  exact ⟨BI.entails_refl, BI.entails_refl⟩

theorem twp_implies_wp (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    twp w E e Φ ⊢ₙ wp w E e Φ := by
  rw [twp_eq, wp_eq]
  exact FP.leastBelowGreatest (step_mono w) _

/-- Returning in any context updates at the current mask and selects its own result. -/
theorem lift_value (k : FP.Kind) {Γ : Type} (W : Γ → World L A) (E : Γ → CoPset)
    (v : Γ → L.Val) (P : Fiber.Pred (Γ × L.Val) A) :
    (programLift k L A).run (fun x => ⟨W x, E x, L.ofVal (v x)⟩) P =
      (Fiber.masked A).run E E (Fiber.pull (fun x => (x,v x)) P) := by
  funext x
  rw [Fiber.Lifting.point]
  cases k
  · exact BI.equiv_iff.mpr (twp_value (W x) (E x) (v x) (fun r => P (x,r)))
  · exact BI.equiv_iff.mpr (wp_value (W x) (E x) (v x) (fun r => P (x,r)))

/-- Open terms specialize the lifting at a constant world. -/
def contextual {Γ : Type} (E : Γ → CoPset) (e : Γ → L.Expr)
    (Φ : Fiber.Pred (Γ × L.Val) A) : Fiber.Pred Γ A :=
  (programLift .nu L A).run (fun x => ⟨w,E x,e x⟩) Φ

theorem contextual_at {Γ : Type} (E : Γ → CoPset) (e : Γ → L.Expr)
    (Φ : Fiber.Pred (Γ × L.Val) A) (x : Γ) :
    contextual w E e Φ x = wp w (E x) (e x) (fun v => Φ (x,v)) :=
  (programLift .nu L A).point (fun y => ⟨w,E y,e y⟩) Φ x

theorem wp_subst {Γ Δ : Type} (f : Δ → Γ) (E : Γ → CoPset) (e : Γ → L.Expr)
    (Φ : Fiber.Pred (Γ × L.Val) A) :
    Fiber.pull f (contextual w E e Φ) =
      contextual w (E ∘ f) (e ∘ f) (Fiber.pull (Fiber.extend f) Φ) :=
  (programLift .nu L A).subst f (fun x => ⟨w,E x,e x⟩) Φ

end Noel
