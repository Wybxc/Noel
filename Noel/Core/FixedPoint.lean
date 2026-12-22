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
