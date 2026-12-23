import Noel.Program.Invariant

/-! Logically atomic specifications. The closing capability is linear.
Abort restores the same client and commit establishes its continuation.
Neither the operation nor the entire verification needs a physical
atomicity certificate. The instructions that open a mask still do. -/
namespace Noel.Atomic
open Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

variable {A X Y : Type} [BI A] [MaskedUpdate A]
variable (E F : CoPset) (α : X → A) (β Φ : X → Y → A)

/-- The client offers its current abstract state. The implementation may
choose one of two ways to close the same opening. -/
abbrev offer (retry : A) : A :=
  someOf fun x => α x ∗ₙ
    ((α x -∗ₙ shift F E retry) ∧ₙ all fun y => β x y -∗ₙ shift F E (Φ x y))

private def body (R : Unit → A) (_ : Unit) : A :=
  shift E F (offer E F α β Φ (R ()))

private theorem monotone : FP.Mono (body E F α β Φ) := by
  intro R S h _
  refine MaskedUpdate.mono (BI.exists_elim fun x => BI.exists_intro_trans x ?_)
  refine BI.sep_mono_right (BI.and_intro ?_ BI.and_elim_r)
  exact Complete.trans BI.and_elim_l (BI.wand_mono_right (MaskedUpdate.mono (h ())))

/-- Aborting may return to the same update any finite number of times.
The greatest fixed point is over assertions, independent of the program WP. -/
def update : A := FP.greatest (body E F α β Φ) ()

theorem open_update :
    update E F α β Φ ⊢ₙ shift E F (offer E F α β Φ (update E F α β Φ)) :=
  FP.unroll (monotone E F α β Φ) ()

theorem close_update :
    shift E F (offer E F α β Φ (update E F α β Φ)) ⊢ₙ update E F α β Φ :=
  FP.roll (monotone E F α β Φ) ()

/-- A client proves the access protocol once with its own retry resource.
This rule never asks the client to reason about the fixed point. -/
theorem introduce {R : A} (h : R ⊢ₙ shift E F (offer E F α β Φ R)) :
    R ⊢ₙ update E F α β Φ :=
  FP.coinduct (F := body E F α β Φ) (X := fun _ => R) (fun _ => h) ()

variable {L : Language}

/-- The client chooses the final postcondition. Its input is provided at
the linearization point, which can be strictly inside the computation. -/
def Triple (w : World L A) (outer inner : CoPset) (e : L.Expr)
    (pre : X → A) (post : X → Y → A) (result : X → Y → L.Val) : Prop :=
  ∀ Q : L.Val → A, update outer inner pre post (fun x y => Q (result x y)) ⊢ₙ wp w outer e Q

variable {E F α β} {w : World L A} {e : L.Expr} {result : X → Y → L.Val}

/-- Use one abstract operation under the caller's own invariant or protocol. -/
theorem Triple.apply (spec : Triple w E F e α β result)
    {R : A} {Q : L.Val → A}
    (client : R ⊢ₙ shift E F (offer E F α β (fun x y => Q (result x y)) R)) :
    R ⊢ₙ wp w E e Q :=
  Complete.trans (introduce _ _ _ _ _ client) (spec Q)

/-- Direct ownership recovers an ordinary, noninterfering WP rule for
the same implementation, even when the accessor changes masks. -/
theorem Triple.sequential (spec : Triple w E F e α β result)
    (sub : F ⊆ E) (x : X) {Q : L.Val → A} (commit : ∀ y, β x y ⊢ₙ Q (result x y)) :
    α x ⊢ₙ wp w E e Q := by
  apply spec.apply
  refine Complete.trans (BI.fupd_reserve sub) (MaskedUpdate.mono ?_)
  refine Complete.trans BI.sep_symm (BI.exists_intro_trans x (BI.sep_mono_right ?_))
  refine BI.and_intro (BI.wand_intro ?_) (BI.forall_intro fun y => BI.wand_intro ?_)
  · exact Complete.trans frame_right (MaskedUpdate.mono BI.emp_sep.mp)
  · exact Complete.trans frame_right
      (MaskedUpdate.mono (Complete.trans BI.emp_sep.mp (commit y)))

end Noel.Atomic
