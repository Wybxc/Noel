import Examples.Cell
import LaterFree.Program.Recursion

/-! Integration test for a non-tail recursive call. A successor invokes the
same tag on its predecessor and adds one to the returned value. The only
recursive premise comes from the group seed after the entry step. -/
namespace LaterFree.Cell
open Iris Iris.BI Iris.Std

def increment (v : Nat) : Expr := .ret (v + 1)

variable {ρ : Code} {A : Type} [BI A] [BIFUpdate A]
variable (w : World (lang ρ) A) (f : Nat) (R : A)

def nonTailSpec (ρ : Code) (f : Nat) (R : A) (i : Nat) : Entry (lang ρ) A :=
  ⟨⟨⊤, .call f i, fun v => iprop(⌜v = i⌝ ∧ R)⟩, R⟩

/-- Each branch works for any family closed under the layers of Section 10.
There is no induction on the input or assumed WP for the function. -/
theorem nonTailBody (zero : ρ f 0 = some (.ret 0))
    (succ : ∀ n, ρ f (n + 1) = some (.seq (.call f n) increment)) (i : Nat) :
    R ⊢ stepWP w (Group.sat w (Group.seed (nonTailSpec ρ f R)))
      (nonTailSpec ρ f R i).query := by
  let post (j v : Nat) := iprop(⌜v = j⌝ ∧ R)
  cases i with
  | zero =>
    refine BI.entails_trans ?_ (step_pure w _ (entry zero))
    apply BI.sForall_intro
    rintro _ ⟨Y, closed, rfl⟩
    refine BI.entails_trans ?_ (closed _)
    apply or_intro_right_trans
    apply or_intro_left_trans
    exact BI.entails_trans (BI.and_intro (BI.pure_intro rfl) BI.entails_refl)
      (wp_return w 0 (Q := post 0))
  | succ m =>
    refine BI.entails_trans ?_ (step_pure w _ (entry (succ m)))
    apply BI.sForall_intro
    rintro _ ⟨Y, closed, rfl⟩
    refine BI.entails_trans ?_ (closed _)
    apply or_intro_right_trans
    apply or_intro_right_trans
    apply or_intro_right_trans
    apply or_intro_left_trans
    apply exists_intro_trans (fun e => Expr.seq e increment)
    apply exists_intro_trans (Expr.call f m)
    apply exists_intro_trans (post m)
    refine BI.and_intro (BI.pure_intro ⟨Language.HasSeq.ctx (L := lang ρ) increment, rfl⟩) ?_
    refine BI.entails_trans sep_emp.mpr (BI.sep_mono ?_ (forall_intro fun v => ?_))
    · apply BI.entails_trans _ (closed _)
      apply or_intro_left_trans
      exact BI.sExists_intro ⟨m, rfl, rfl⟩
    · apply BI.wand_intro
      refine BI.entails_trans BI.emp_sep.mp ?_
      refine BI.entails_trans ?_ (closed _)
      apply or_intro_right_trans
      apply or_intro_left_trans
      refine BI.entails_trans ?_ (wp_pure_step w (Language.HasSeq.ret (L := lang ρ) v increment))
      refine BI.entails_trans ?_ (wp_return w (v + 1) (Q := post (m + 1)))
      exact and_mono_left (pure_mono (congrArg Nat.succ))

/-- Export the ordinary WP. Only this last call needs group soundness. -/
theorem nonTail (zero : ρ f 0 = some (.ret 0))
    (succ : ∀ n, ρ f (n + 1) = some (.seq (.call f n) increment)) (n : Nat) :
    R ⊢ WP[w] (Expr.call f n) {{ v, ⌜v = n⌝ ∧ R }} :=
  wp_group w (nonTailSpec ρ f R) (nonTailBody w f R zero succ) n

end LaterFree.Cell
