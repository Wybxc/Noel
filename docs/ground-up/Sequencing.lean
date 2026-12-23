import Noel.Canon.Soundness
import Noel.Program.Adequacy
import Noel.Vault.Invariant

/- A counterexample to ordinary compatibility for the actual four proof
   rules. There is one physical step, from start to a stuck instruction.
   The identity context alone suffices on the left of the inequality.
   The same example separates two criteria for the sequencing rule in
   isolation, even though the full set of rules satisfies the weaker bound
   with saturated residuals. -/
namespace Noel.Canon.Paper.Sequencing
open Connectives MaskedUpdate Jingle.Std
open scoped Noel.Logic

/- Including the step rule makes the condition with saturated residuals
   derivable for the combined operator. An individual rule (in particular,
   sequencing alone) need not include the step rule. -/
theorem saturatedBound {I A : Type} [BI A] {step rule : Operator I A}
    (m : FP.Mono step) (ok : Compatible step rule)
    (hasStep : ∀ Y, FP.Below (step Y) (rule Y)) (Y : I → A) :
    FP.Below (rule (step Y)) (step (saturated rule Y)) := by
  let C := saturated rule Y
  have cl : FP.Below (rule C) C := rules_le ok.mono Y
  have le : FP.Below (step Y) (step C) := m (seed_le ok.mono Y)
  have sub : FP.Below (step Y) (fun q => C q ∧ₙ step C q) := fun q =>
    BI.and_intro (Complete.trans (le q) (Complete.trans (hasStep C q) (cl q))) (le q)
  exact fun q => Complete.trans (ok.mono sub q) (ok.advance C cl q)

theorem combinedBound {L : Language} {A : Type} [BI A] [MaskedUpdate A]
    (world : World L A) (Y : Family L A) :
    FP.Below (rules world (stepWP world Y)) (stepWP world (sat world Y)) :=
  saturatedBound (step_mono world) (rulesOK world)
    (fun _ _ => BI.or_intro_right_trans (BI.or_intro_right_trans BI.or_intro_r)) Y

#print axioms combinedBound

inductive Expr where
  | ret (value : Bool)
  | start
  | stuck

open Expr

abbrev machine : Language where
  Expr := Expr
  Val := Bool
  State := Unit
  ofVal := ret
  toVal e := match e with
    | ret v => some v
    | _ => none
  step e _ t _ fs := e = start ∧ t = stuck ∧ fs = []
  to_of _ := rfl
  of_to := by rintro (_ | _ | _) v h <;> cases h <;> rfl
  no_value_step := by rintro _ _ _ _ _ ⟨rfl, _, _⟩; rfl

private theorem next : machine.PureStep start stuck :=
  ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun h => ⟨h.2.1, Subsingleton.elim _ _, h.2.2⟩⟩

private theorem identity : machine.IsCtx id :=
  ⟨fun h => h, fun h => h, fun _ h => ⟨_, rfl, h⟩⟩

variable (s : Ghost.Signature)

abbrev w : World machine (iProp s) := ⟨fun _ => emp, fun _ => emp⟩
abbrev onlyTrue : Bool → iProp s := fun b => Connectives.pure (b = true)
abbrev anyResult : Bool → iProp s := fun _ => Connectives.pure True
abbrev X : Family machine (iProp s) :=
  fun q => Connectives.pure (q.expr = stuck ∧ q.post = onlyTrue s)
abbrev F := stepWP (w s)
abbrev G := rules (w s)

private theorem left :
    emp ⊢ₙ bindLayer (F s (X s)) ⟨⊤, start, anyResult s⟩ := by
  refine BI.exists_intro_trans id (BI.exists_intro_trans start (BI.exists_intro_trans (onlyTrue s) ?_))
  refine BI.and_intro (BI.pure_intro ⟨identity, rfl⟩) ?_
  refine Complete.trans BI.emp_sep.mpr (BI.sep_mono ?_ ?_)
  · exact Complete.trans (BI.pure_intro ⟨rfl, rfl⟩) (step_pure (w s) (X s) next)
  · refine BI.forall_intro fun b => BI.wand_intro ?_
    change _ ⊢ₙ stepWP (w s) (X s) ⟨⊤, machine.ofVal b, anyResult s⟩
    rw [step_value]
    exact Complete.trans (BI.pure_intro trivial) BI.fupd_intro

private theorem impossible :
    ¬ (emp ⊢ₙ shift ⊤ ⊤ (Connectives.pure False : iProp s)) := by
  intro bad
  let post : machine.Val → Prop := fun _ => False
  have h : emp ⊢ₙ wp (w s) ⊤ (ret true) (fun v => Connectives.pure (post v)) :=
    Complete.trans bad (wp_value (w s) ⊤ true (fun v => Connectives.pure (post v))).mpr
  have init : Initial (Vault.model s) (w s) (ret true) () post := by
    have u := Vault.start_pool (Vault.denote (s := s)) (u := RA.unit) RA.unit_ok
    have use : Vault.userOwn (s := s) RA.unit ⊢ₙ
        (w s).state () ∗ₙ wp (w s) ⊤ (ret true) (fun v => Connectives.pure (post v)) :=
      Complete.trans BIAffine.drop (Complete.trans h BI.emp_sep.mpr)
    exact ⟨_, BI.sep_mono_right (P := (Vault.model s).pool ⊤) use _ u⟩
  exact (adequacy (Vault.model s) (w s) init).result (v := true) .refl rfl

private theorem atStuck (Y : Family machine (iProp s)) :
    F s Y ⟨⊤, stuck, anyResult s⟩ ⊢ₙ shift ⊤ ⊤ (Connectives.pure False) := by
  unfold F stepWP
  dsimp only
  refine Complete.trans (BI.forall_elim ()) ?_
  refine Complete.trans BI.sep_emp.mpr (Complete.trans BI.wand_elim_left ?_)
  refine Complete.trans (MaskedUpdate.mono ?_) MaskedUpdate.trans
  refine BI.pure_elim _ BI.and_elim_l ?_
  rintro ⟨_, _, _, h⟩
  cases h.1

/- With sequencing alone, the postcondition can never change. The hole
   must accept true, so the continuation at true must itself carry a
   derivation with the postcondition of the conclusion. -/
private abbrev withPost : Family machine (iProp s) :=
  fun q => Connectives.pure (q.post = onlyTrue s)

private theorem startPost : FP.Below (X s) (withPost s) :=
  fun _ => BI.pure_mono And.right

private theorem keepPost : FP.Below (bindLayer (withPost s)) (withPost s) := by
  intro q
  refine BI.exists_elim fun K => BI.exists_elim fun e => BI.exists_elim fun P => ?_
  refine Complete.trans BI.and_elim_r ?_
  refine BI.pure_elim _ BI.sep_elim_left ?_
  intro eq
  change P = onlyTrue s at eq
  subst P
  refine Complete.trans (BI.sep_mono (BI.pure_intro (rfl : true = true))
    (BI.forall_elim true)) ?_
  exact BI.wand_elim_right

private theorem different :
    withPost s ⟨⊤, stuck, anyResult s⟩ ⊢ₙ Connectives.pure False := by
  apply BI.pure_mono
  intro eq
  change anyResult s = onlyTrue s at eq
  have yes : (anyResult s false).holds ⟨RA.unit, RA.unit_ok⟩ := trivial
  rw [eq] at yes
  exact Bool.false_ne_true yes

private theorem rightResidual :
    G s (X s) ⟨⊤, stuck, anyResult s⟩ ⊢ₙ shift ⊤ ⊤ (Connectives.pure False) := by
  refine BI.or_elim ?_ (BI.or_elim ?_ (BI.or_elim ?_ (atStuck s (X s))))
  · exact Complete.trans (wp_unfold (w s) ⊤ stuck (anyResult s)).mp (atStuck s _)
  · exact MaskedUpdate.mono (Complete.trans (startPost s _) (different s))
  · exact Complete.trans (bindLayer_mono (startPost s) _) (Complete.trans (keepPost s _)
      (Complete.trans (different s) BI.fupd_intro))

private theorem right (Y : Family machine (iProp s))
    (bad : Y ⟨⊤, stuck, anyResult s⟩ ⊢ₙ shift ⊤ ⊤ (Connectives.pure False)) :
    F s Y ⟨⊤, start, anyResult s⟩ ⊢ₙ shift ⊤ ⊤ (Connectives.pure False) := by
  unfold F stepWP
  dsimp only
  refine Complete.trans (BI.forall_elim ()) ?_
  refine Complete.trans BI.sep_emp.mpr (Complete.trans BI.wand_elim_left ?_)
  refine Complete.trans (MaskedUpdate.mono ?_) MaskedUpdate.trans
  refine Complete.trans BI.and_elim_r ?_
  refine Complete.trans (BI.forall_elim stuck) ?_
  refine Complete.trans (BI.forall_elim ()) ?_
  refine Complete.trans (BI.forall_elim []) ?_
  refine Complete.trans (BI.pure_imp_elim (next.progress ())) ?_
  refine Complete.trans (MaskedUpdate.mono ?_) MaskedUpdate.trans
  exact Complete.trans BI.sep_elim_right (Complete.trans BI.sep_elim_left bad)

theorem ordinaryFails :
    ¬ FP.Below (G s (F s (X s))) (F s (G s (X s))) := by
  intro h
  have hleft : emp ⊢ₙ G s (F s (X s)) ⟨⊤, start, anyResult s⟩ :=
    BI.or_intro_right_trans (BI.or_intro_right_trans (BI.or_intro_left_trans (left s)))
  exact impossible s (Complete.trans hleft (Complete.trans (h _) (right s _ (rightResidual s))))

theorem bindFailsSaturatedBound :
    ¬ FP.Below (bindLayer (F s (X s))) (F s (saturated bindLayer (X s))) := by
  intro h
  have closed : FP.Below (saturated bindLayer (X s)) (withPost s) :=
    FP.induct (F := fun Y q => X s q ∨ₙ bindLayer Y q)
      (fun q => BI.or_elim (startPost s q) (keepPost s q))
  have bad : saturated bindLayer (X s) ⟨⊤, stuck, anyResult s⟩ ⊢ₙ
      shift ⊤ ⊤ (Connectives.pure False) :=
    Complete.trans (closed _) (Complete.trans (different s) BI.fupd_intro)
  exact impossible s (Complete.trans (left s) (Complete.trans (h _) (right s _ bad)))

theorem bindCondition : Compatible (F s) bindLayer := bindOK (w s)

theorem closedFamilyCondition : Compatible (F s) (G s) := rulesOK (w s)

#print axioms bindCondition
#print axioms bindFailsSaturatedBound
#print axioms ordinaryFails
#print axioms closedFamilyCondition

end Noel.Canon.Paper.Sequencing
