import Noel.Canon.Soundness

/-! A sufficient, compositional test for adding rules to a least closure
used inside a greatest fixed point. No change to the definition of WP. -/
namespace Noel.Study
open scoped Noel.Logic
open Canon
variable {I A : Type} [BI A]

abbrev Operator (I A : Type) := (I → A) → I → A

/-- Each rule may use closure under itself. Its progressive inputs provide
both the current approximation and evidence for the next physical step. -/
structure Compatible (F K : Operator I A) : Prop where
  mono : FP.Mono K
  advance : ∀ C, FP.Below (K C) C →
    FP.Below (K (fun q => C q ∧ₙ F C q)) (F C)

def eitherRule (K H : Operator I A) : Operator I A :=
  fun X q => K X q ∨ₙ H X q

variable {F K H : Operator I A}

theorem Compatible.merge (x : Compatible F K) (y : Compatible F H) :
    Compatible F (eitherRule K H) where
  mono := fun _ _ h q =>
    BI.or_elim (BI.or_left (x.mono h q)) (BI.or_right (y.mono h q))
  advance := fun C h q =>
    BI.or_elim
      (x.advance C (fun t => Complete.trans BI.or_intro_l (h t)) q)
      (y.advance C (fun t => Complete.trans BI.or_intro_r (h t)) q)

theorem stepRule (m : FP.Mono F) : Compatible F F where
  mono := m
  advance := fun _ _ => m (fun _ => BI.and_elim_l)

def saturated (K : Operator I A) (S : I → A) :=
  FP.least (fun X q => S q ∨ₙ K X q)

/-- Stronger than the seed conclusion. The entire saturated family is
sound once every seed has paid for one real step. -/
theorem Compatible.sound (k : Compatible F K) (S : I → A)
    (guarded : FP.Below S (F (saturated K S))) :
    FP.Below (saturated K S) (FP.greatest F) := by
  let C := saturated K S
  let G : Operator I A := fun X q => S q ∨ₙ K X q
  have gm : FP.Mono G := fun _ _ h q =>
    BI.or_elim BI.or_intro_l (BI.or_right (k.mono h q))
  have roll : FP.Below (G C) C := FP.rollLeast gm
  have closed : FP.Below (K C) C := fun q => Complete.trans BI.or_intro_r (roll q)
  let D := fun q => C q ∧ₙ F C q
  have pf : FP.Below (G D) D := fun q =>
    BI.or_elim
      (BI.and_intro (Complete.trans BI.or_intro_l (roll q)) (guarded q))
      (BI.and_intro (Complete.trans (k.mono (fun _ => BI.and_elim_l) q) (closed q))
        (k.advance C closed q))
  have paid : FP.Below C D := FP.induct (F := G) pf
  exact FP.coinduct (fun q => Complete.trans (paid q) BI.and_elim_r)

variable {L : Language} [MaskedUpdate A] (w : World L A)

abbrev knownRule : Operator (Query L A) A :=
  fun _ q => wp w q.mask q.expr q.post
abbrev maskRule (L : Language) (A : Type) [BI A] [MaskedUpdate A] :
    Operator (Query L A) A :=
  (Fiber.masked A).run Query.mask Query.mask

theorem knownOK : Compatible (stepWP w) (knownRule w) where
  mono := fun _ _ _ _ => Complete.refl
  advance _ h q :=
    Complete.trans (wp_unfold w q.mask q.expr q.post).mp
      (step_mono w (fun t =>
        Complete.trans (BI.entails_of_eq (wp_eq w t.mask t.expr t.post).symm) (h t)) q)

theorem maskOK : Compatible (stepWP w) (maskRule L A) where
  mono := fun _ _ h q => MaskedUpdate.mono (h q)
  advance C _ q :=
    Complete.trans (MaskedUpdate.mono BI.and_elim_r) (absorb_stepWP w C q)

theorem bindOK : Compatible (stepWP w) bindLayer :=
  ⟨fun _ _ h => bindLayer_mono h, fun _ h => bindLayer_step w h⟩

/-- The combined layer with the seed added back is definitionally Canon.layer.
All four component proofs are independent of the choice of seed. -/
theorem checkedClosure (S : Family L A)
    (progress : FP.Below S (stepWP w (sat w S))) :
    FP.Below (sat w S) (FP.greatest (stepWP w)) :=
  ((knownOK w).merge ((maskOK w).merge
    ((bindOK w).merge (stepRule (step_mono w))))).sound S progress

end Noel.Study
