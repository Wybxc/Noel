import Iris.BI.BI

/-! External (HOL-style) fixed points in the entailment order.
No index or continuity hypothesis is involved. -/
namespace LaterFree.FP
open Iris Iris.BI

variable {I A : Type} [BI A]

def Below (P Q : I → A) : Prop := ∀ i, P i ⊢ Q i

def Mono (F : (I → A) → I → A) : Prop :=
  ∀ ⦃P Q⦄, Below P Q → Below (F P) (F Q)

/-- The join of all post-fixed families. -/
def greatest (F : (I → A) → I → A) (i : I) : A :=
  BIBase.sExists fun p => ∃ X, Below X (F X) ∧ X i = p

/-- The meet of all pre-fixed families. -/
def least (F : (I → A) → I → A) (i : I) : A :=
  BIBase.sForall fun p => ∃ X, Below (F X) X ∧ X i = p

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
    greatest F i ⊣⊢ F (greatest F) i := ⟨unroll m i, roll m i⟩

end LaterFree.FP
