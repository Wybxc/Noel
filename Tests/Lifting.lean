import Noel.Program.Lifting
import Tests.Updates

/-! Vary the world, mask, expression, continuation and frame together.
Both choices of fixed point must use the same context discipline. -/
namespace Noel.Tests.Lifting
open Fiber
open scoped Noel.Logic Noel.Fiber

variable {L : Language} {A : Type} [BI A] [MaskedUpdate A]
variable (k : FP.Kind) (W : Bool → World L A) (e : Bool → L.Expr)
variable (Φ : Pred (Bool × L.Val) A)

theorem swap :
    pull Bool.not (liftWP k W Updates.pick e Φ) =
      liftWP k (W ∘ Bool.not) (Updates.pick ∘ Bool.not) (e ∘ Bool.not)
        (fun z => Φ (!z.1,z.2)) :=
  lift_subst k W Updates.pick e Bool.not Φ

theorem frame (R : Pred Bool A) :
    liftWP k W Updates.pick e Φ ∗ₙ R ⊢ₙ
      liftWP k W Updates.pick e (fun z => Φ z ∗ₙ R z.1) :=
  lift_frame k W Updates.pick e Φ R

/-- The two branches choose different masks, even at a value. -/
theorem values (v : Bool → L.Val) :
    liftWP k W Updates.pick (L.ofVal ∘ v) Φ =
      fun b => MaskedUpdate.shift (Updates.pick b) (Updates.pick b) (Φ (b,v b)) :=
  lift_value k W Updates.pick v Φ

/-- Evaluation contexts may differ between branches. The continuation
selects the frame for that branch and the value for this return. -/
theorem bind (K : Bool → L.Expr → L.Expr) (ok : ∀ b, L.IsCtx (K b)) :
    liftWP k W Updates.pick e (fun z =>
      liftWP k W Updates.pick (fun b => K b (L.ofVal z.2)) Φ z.1) ⊢ₙ
      liftWP k W Updates.pick (fun b => K b (e b)) Φ :=
  lift_bind k W Updates.pick e K ok Φ

omit [BI A] [MaskedUpdate A] in
/-- A postcondition may branch on a future result. Such a family cannot in
general be pulled back from a frame already present before execution. -/
theorem future {P Q : A} (h : P ≠ Q) :
    ¬ ∃ R : Pred Bool A, pull (Prod.fst : Bool × Bool → Bool) R =
      fun z => if z.2 then Q else P := by
  rintro ⟨R,eq⟩
  exact h ((congrFun eq (false,false)).symm.trans (congrFun eq (false,true)))

end Noel.Tests.Lifting
