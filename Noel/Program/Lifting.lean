import Noel.Program.Rules

/-! Parameterized program rules. The world, masks, expression and evaluation
context may all depend on a free variable. A returned value is a new variable. -/
namespace Noel
open Jingle.Std Fiber
open scoped Noel.Logic Noel.Fiber

variable {L : Language} {A Γ Δ : Type} [BI A] [MaskedUpdate A]
variable (k : FP.Kind) (W : Γ → World L A) (E : Γ → CoPset) (e : Γ → L.Expr)

/-- Lift the existing transformer in each context, with no new fixed point. -/
def liftWP : Pred (Γ × L.Val) A → Pred Γ A :=
  Frame.inContext fun x =>
    match k with
    | .mu => twp (W x) (E x) (e x)
    | .nu => wp (W x) (E x) (e x)

theorem lift_subst (f : Δ → Γ) (Φ : Pred (Γ × L.Val) A) :
    pull f (liftWP k W E e Φ) =
      liftWP k (W ∘ f) (E ∘ f) (e ∘ f) (pull (extend f) Φ) := by
  unfold liftWP
  exact Frame.subst _ f Φ

theorem lift_frame (Φ : Pred (Γ × L.Val) A) (R : Pred Γ A) :
    liftWP k W E e Φ ∗ₙ R ⊢ₙ liftWP k W E e (Φ ∗ₙ pull Prod.fst R) := by
  apply Frame.contextual_frame
  intro x P S
  cases k
  · exact twp_frame (W x) S
  · exact wp_frame (W x) S

theorem lift_value (v : Γ → L.Val) (Φ : Pred (Γ × L.Val) A) :
    liftWP k W E (L.ofVal ∘ v) Φ = masked E E (pull (fun x => (x,v x)) Φ) := by
  funext x
  cases k
  · exact BI.equiv_iff.mpr (twp_value (W x) (E x) (v x) (fun r => Φ (x,r)))
  · exact BI.equiv_iff.mpr (wp_value (W x) (E x) (v x) (fun r => Φ (x,r)))

theorem lift_bind (K : Γ → L.Expr → L.Expr) (h : ∀ x, L.IsCtx (K x))
    (Φ : Pred (Γ × L.Val) A) :
    liftWP k W E e (fun z => liftWP k W E (fun x => K x (L.ofVal z.2)) Φ z.1) ⊢ₙ
      liftWP k W E (fun x => K x (e x)) Φ := by
  intro x
  cases k
  · exact twp_bind (W x) (E := E x) (e := e x) (Q := fun v => Φ (x,v)) (h x)
  · exact wp_bind (W x) (E := E x) (e := e x) (Q := fun v => Φ (x,v)) (h x)

end Noel
