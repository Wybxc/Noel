import Noel.Canon.Closure
import Noel.Program.Rules

/-! A sufficient, compositional test for adding rules to a least closure
used inside a greatest fixed point. No change to the definition of WP. -/
namespace Noel.Canon
open scoped Noel.Logic
variable {I A : Type} [BI A]

/-- Each rule may use closure under itself. Its progressive inputs provide
both the current approximation and evidence for the next physical step. -/
structure Compatible (F K : Operator I A) : Prop where
  mono : FP.Mono K
  advance : ∀ C, FP.Below (K C) C →
    FP.Below (K (fun q => C q ∧ₙ F C q)) (F C)

variable {F K H : Operator I A}

theorem Compatible.merge (x : Compatible F K) (y : Compatible F H) :
    Compatible F (eitherRule K H) where
  mono := fun _ _ h q =>
    BI.or_elim (BI.or_intro_left_trans (x.mono h q)) (BI.or_intro_right_trans (y.mono h q))
  advance := fun C h q =>
    BI.or_elim
      (x.advance C (fun t => Complete.trans BI.or_intro_l (h t)) q)
      (y.advance C (fun t => Complete.trans BI.or_intro_r (h t)) q)

theorem stepRule (m : FP.Mono F) : Compatible F F where
  mono := m
  advance := fun _ _ => m (fun _ => BI.and_elim_l)

/-- Stronger than the seed conclusion. The entire saturated family is
sound once every seed has paid for one real step. -/
theorem Compatible.sound (k : Compatible F K) (S : I → A)
    (guarded : FP.Below S (F (saturated K S))) :
    FP.Below (saturated K S) (FP.greatest F) := by
  let C := saturated K S
  let G : Operator I A := fun X q => S q ∨ₙ K X q
  have closed : FP.Below (K C) C := rules_le k.mono S
  let D := fun q => C q ∧ₙ F C q
  have pf : FP.Below (G D) D := fun q =>
    BI.or_elim
      (BI.and_intro (seed_le k.mono S q) (guarded q))
      (BI.and_intro (Complete.trans (k.mono (fun _ => BI.and_elim_l) q) (closed q))
        (k.advance C closed q))
  have paid : FP.Below C D := FP.induct (F := G) pf
  exact FP.coinduct (fun q => Complete.trans (paid q) BI.and_elim_r)

variable {L : Language} [MaskedUpdate A] (w : World L A)

theorem knownOK : Compatible (stepWP w) (knownRule w) where
  mono := fun _ _ _ _ => Complete.refl
  advance _ h q :=
    Complete.trans (wp_unfold w q.mask q.expr q.post).mp
      (step_mono w h q)

theorem maskOK : Compatible (stepWP w) (maskRule L A) where
  mono := fun _ _ h q => MaskedUpdate.mono (h q)
  advance C _ q :=
    Complete.trans (MaskedUpdate.mono BI.and_elim_r) (absorb_stepWP w C q)

end Noel.Canon
