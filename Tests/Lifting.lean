import Noel.Program.Rules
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
    pull Bool.not ((programLift k L A).run (fun b => ⟨W b, Updates.pick b, e b⟩) Φ) =
      (programLift k L A).run (fun b => ⟨W (!b), Updates.pick (!b), e (!b)⟩)
        (fun z => Φ (!z.1,z.2)) :=
  (programLift k L A).subst Bool.not _ Φ

theorem frame (R : Pred Bool A) :
    let c : Bool → Computation L A := fun b => ⟨W b, Updates.pick b, e b⟩
    (programLift k L A).run c Φ ∗ₙ R ⊢ₙ
      (programLift k L A).run c (fun z => Φ z ∗ₙ R z.1) :=
  (programLift k L A).frame _ Φ R

/-- The two branches choose different masks, even at a value. -/
theorem values (v : Bool → L.Val) :
    (programLift k L A).run (fun b => ⟨W b, Updates.pick b, L.ofVal (v b)⟩) Φ =
      fun b => MaskedUpdate.shift (Updates.pick b) (Updates.pick b) (Φ (b,v b)) :=
  lift_value k W Updates.pick v Φ

omit [BI A] [MaskedUpdate A] in
/-- A postcondition may branch on a future result. Such a family cannot in
general be pulled back from a frame already present before execution. -/
theorem future {P Q : A} (h : P ≠ Q) :
    ¬ ∃ R : Pred Bool A, pull (Prod.fst : Bool × Bool → Bool) R =
      fun z => if z.2 then Q else P := by
  rintro ⟨R,eq⟩
  exact h ((congrFun eq (false,false)).symm.trans (congrFun eq (false,true)))

end Noel.Tests.Lifting
