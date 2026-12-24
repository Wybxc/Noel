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

/- A triple consumes its client update. Prove the update rules first. -/
section Masks
variable {E F α β Φ} {D : CoPset}

/-- Reserve a disjoint set of names for the duration of a whole opening. -/
theorem update_frame (left : E ## D) (right : F ## D) :
    update E F α β Φ ⊢ₙ update (E ∪ D) (F ∪ D) α β Φ := by
  apply introduce
  refine Complete.trans (open_update _ _ _ _ _) ?_
  refine Complete.trans (Jingle.fupd_mask_frame_right left) (MaskedUpdate.mono ?_)
  refine BI.exists_elim fun x => BI.exists_intro_trans x (BI.sep_mono_right ?_)
  apply BI.and_intro
  · exact Complete.trans BI.and_elim_l (BI.wand_mono_right (Jingle.fupd_mask_frame_right right))
  · refine Complete.trans BI.and_elim_r (BI.forall_intro fun y => ?_)
    exact Complete.trans (BI.forall_elim y) (BI.wand_mono_right (Jingle.fupd_mask_frame_right right))

/-- A client can set aside permissions left over after opening. Both exits
must restore them before returning to the original protocol. -/
theorem update_inner (sub : D ⊆ F) :
    update E F α β Φ ⊢ₙ update E D α β Φ := by
  apply introduce
  refine Complete.trans (open_update _ _ _ _ _) (Complete.trans (MaskedUpdate.mono ?_) MaskedUpdate.trans)
  refine Complete.trans (BI.fupd_reserve sub) (MaskedUpdate.mono ?_)
  refine Complete.trans BI.sep_exists_left.mp (BI.exists_elim fun x => BI.exists_intro_trans x ?_)
  let close : A := shift D F emp
  have restore {P Q : A} : close ∗ₙ (P -∗ₙ shift F E Q) ⊢ₙ (P -∗ₙ shift D E Q) := by
    apply BI.wand_intro
    refine Complete.trans BI.sep_assoc_l (Complete.trans (BI.sep_mono_right BI.wand_elim_left) ?_)
    exact Complete.trans frame_right (Complete.trans (MaskedUpdate.mono BI.emp_sep.mp) MaskedUpdate.trans)
  refine Complete.trans BI.sep_left_comm.mp (BI.sep_mono_right (BI.and_intro ?_ ?_))
  · exact Complete.trans (BI.sep_mono_right BI.and_elim_l) restore
  · exact BI.forall_intro fun y => Complete.trans
      (BI.sep_mono_right (Complete.trans BI.and_elim_r (BI.forall_elim y))) restore
end Masks

variable {L : Language}

/-- A first-class, spatial contract for a closed program. The client
chooses Q and supplies an atomic update at the linearization point.
The explicit pair uses the outer mask for execution by default. -/
abbrev Triple (w : World L A) (outer inner : CoPset) (e : L.Expr)
    (pre : X → A) (post : X → Y → A) (result : X → Y → L.Val)
    (run : CoPset := outer) : A :=
  all fun Q : L.Val → A =>
    update outer inner pre post (fun x y => Q (result x y)) -∗ₙ wp w run e Q

/-- One mask D names the implementation's private permissions.
The client may use the complement, and the program runs at the full mask. -/
abbrev Triple.single (w : World L A) (D : CoPset) (e : L.Expr)
    (pre : X → A) (post : X → Y → A) (result : X → Y → L.Val) : A :=
  Triple w (⊤ \ D) ∅ e pre post result (run := ⊤)

variable {E F α β} {w : World L A} {e : L.Expr} {result : X → Y → L.Val} {run : CoPset}

/-- A closed proof of the assertion gives exactly the client entailments. -/
theorem Triple.valid_iff :
    (emp ⊢ₙ Triple w E F e α β result run) ↔
      ∀ Q : L.Val → A, update E F α β (fun x y => Q (result x y)) ⊢ₙ wp w run e Q :=
  ⟨fun h Q => Complete.trans BI.emp_sep.mpr (BI.wand_elim (Complete.trans h (BI.forall_elim Q))),
   fun h => BI.forall_intro fun Q => BI.entails_wand_emp (h Q)⟩

/-- Supplying the update consumes the spatial contract. -/
theorem Triple.elim (Q : L.Val → A) :
    Triple w E F e α β result run ∗ₙ update E F α β (fun x y => Q (result x y)) ⊢ₙ wp w run e Q :=
  BI.wand_elim (BI.forall_elim Q)

/-- A proof at the full outer mask and inner mask D supplies the contract
with private mask D. The outer and inner masks of the client's update both
change, while the execution mask stays fixed. -/
theorem Triple.reserve (D : CoPset) :
    Triple w ⊤ D e α β result ⊢ₙ Triple.single w D e α β result := by
  refine BI.forall_intro fun Q => BI.wand_intro ?_
  refine Complete.trans (BI.sep_mono_right ?_) (Triple.elim Q)
  have lift := update_frame (α := α) (β := β) (Φ := fun x y => Q (result x y))
    (LawfulSet.disjoint_symm (LawfulSet.disjoint_diff_right (s₁ := D) (s₂ := ⊤)))
    LawfulSet.disjoint_empty_left
  rwa [LawfulSet.union_empty_left, LawfulSet.union_comm, LawfulSet.subset_union_diff CoPset.subseteq_top] at lift

/-- A client that only needs to remove some of its permissions can also
use a contract whose protocol expects a smaller inner mask. -/
theorem Triple.weakenInner {D : CoPset} (sub : F ⊆ D) :
    Triple w E F e α β result run ⊢ₙ Triple w E D e α β result run :=
  BI.forall_intro fun Q => BI.wand_intro
    (Complete.trans (BI.sep_mono_right (update_inner sub)) (Triple.elim Q))

/-- A client of a verified library supplies its own abort and commit proof. -/
theorem Triple.apply (spec : emp ⊢ₙ Triple w E F e α β result run)
    {R : A} {Q : L.Val → A}
    (client : R ⊢ₙ shift E F (offer E F α β (fun x y => Q (result x y)) R)) :
    R ⊢ₙ wp w run e Q :=
  Complete.trans (introduce _ _ _ _ _ client) (Triple.valid_iff.mp spec Q)

/-- Direct ownership recovers a sequential specification. -/
theorem Triple.sequential (spec : emp ⊢ₙ Triple w E F e α β result run)
    (sub : F ⊆ E) (x : X) {Q : L.Val → A} (commit : ∀ y, β x y ⊢ₙ Q (result x y)) :
    α x ⊢ₙ wp w run e Q := by
  apply Triple.apply spec
  refine Complete.trans (BI.fupd_reserve sub) (MaskedUpdate.mono ?_)
  refine Complete.trans BI.sep_symm (BI.exists_intro_trans x (BI.sep_mono_right ?_))
  refine BI.and_intro (BI.wand_intro ?_) (BI.forall_intro fun y => BI.wand_intro ?_)
  · exact Complete.trans frame_right (MaskedUpdate.mono BI.emp_sep.mp)
  · exact Complete.trans frame_right
      (MaskedUpdate.mono (Complete.trans BI.emp_sep.mp (commit y)))

end Noel.Atomic
