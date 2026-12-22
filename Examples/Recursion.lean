import Examples.Cell
import Noel.Canon.Soundness

/-! Integration test for a non-tail recursive call. A successor invokes the
same tag on its predecessor and adds one to the returned value. The only
recursive premise comes from the group seed after the entry step. -/
namespace Noel.Cell
open Iris.BI Iris.Std Noel.Carol
open Noel.Canon
open scoped Noel.Carol.Local

def increment (v : Nat) : Expr := .ret (v + 1)

variable {ρ : Code} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World (lang ρ) A) (f : Nat) (R : A)

def nonTailSpec (ρ : Code) (f : Nat) (R : A) (i : Nat) : Entry (lang ρ) A :=
  ⟨⟨⊤, .call f i, fun v => iprop(⌜v = i⌝ ∧ R)⟩, R⟩

/-- Each branch works for any family closed under the layers of Section 10.
There is no induction on the input or assumed WP for the function. -/
theorem nonTailBody (zero : ρ f 0 = some (.ret 0))
    (succ : ∀ n, ρ f (n + 1) = some (.seq (.call f n) increment)) (i : Nat) :
    R ⊢ stepWP w (Canon.sat w (Canon.seed (nonTailSpec ρ f R)))
      (nonTailSpec ρ f R i).query := by
  let post (j v : Nat) := iprop(⌜v = j⌝ ∧ R)
  cases i with
  | zero =>
    refine BI.entails_trans ?_ (step_pure w _ (entry zero))
    apply BI.sForall_intro
    rintro _ ⟨Y, closed, rfl⟩
    refine BI.entails_trans ?_ (closed _)
    apply BI.or_right
    apply BI.or_left
    exact BI.entails_trans (BI.and_intro (BI.pure_intro rfl) BI.entails_refl)
      (wp_return w 0 (Q := post 0))
  | succ m =>
    refine BI.entails_trans ?_ (step_pure w _ (entry (succ m)))
    apply BI.sForall_intro
    rintro _ ⟨Y, closed, rfl⟩
    refine BI.entails_trans ?_ (closed _)
    apply BI.or_right
    apply BI.or_right
    apply BI.or_right
    apply BI.or_left
    apply BI.witness (fun e => Expr.seq e increment)
    apply BI.witness (Expr.call f m)
    apply BI.witness (post m)
    refine BI.and_intro (BI.pure_intro ⟨Language.HasSeq.ctx (L := lang ρ) increment, rfl⟩) ?_
    refine BI.entails_trans BI.sep_emp.mpr (BI.sep_mono ?_ (BI.all_intro fun v => ?_))
    · apply BI.entails_trans _ (closed _)
      apply BI.or_left
      exact BI.sExists_intro ⟨m, rfl, rfl⟩
    · apply BI.wand_intro
      refine BI.entails_trans BI.emp_sep.mp ?_
      refine BI.entails_trans ?_ (closed _)
      apply BI.or_right
      apply BI.or_left
      refine BI.entails_trans ?_ (wp_pure_step w (Language.HasSeq.ret (L := lang ρ) v increment))
      refine BI.entails_trans ?_ (wp_return w (v + 1) (Q := post (m + 1)))
      exact BI.and_intro
        (Complete.trans BI.and_elim_l (BI.pure_elim' (fun h => BI.pure_intro (congrArg Nat.succ h))))
        BI.and_elim_r

/-- Export the ordinary WP. Only this last call needs group soundness. -/
theorem nonTail (zero : ρ f 0 = some (.ret 0))
    (succ : ∀ n, ρ f (n + 1) = some (.seq (.call f n) increment)) (n : Nat) :
    letI := Local.ofWorld w
    R ⊢ WP (Expr.call f n) { v => ⌜v = n⌝ ∧ R } :=
  wp_group w (nonTailSpec ρ f R) (nonTailBody w f R zero succ) n

end Noel.Cell
