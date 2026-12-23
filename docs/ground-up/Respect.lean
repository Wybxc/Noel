import Noel.Canon.Compatibility

/- Verification note for the paper. The order-theoretic formulation of Paco's
   wrespectful1 uses Noel's least closure in place of rclo1. Monotonicity
   lets us admit every subfamily of that closure. -/
namespace Noel.Canon
namespace Paper
open scoped Noel.Logic
variable {I A : Type} [BI A] {F K : Operator I A}

def WeakRespect (F K : Operator I A) : Prop :=
  FP.Mono K ∧ ∀ X Y, FP.Below X Y → FP.Below X (F Y) →
    FP.Below (K X) (F (saturated K Y))

theorem compatible_iff_weakRespect (m : FP.Mono F) :
    Compatible F K ↔ WeakRespect F K := by
  constructor
  · intro h
    refine ⟨h.mono, ?_⟩
    intro X Y le step
    let C := saturated K Y
    have sub : FP.Below Y C := seed_le h.mono Y
    have inside : FP.Below X (fun q => C q ∧ₙ F C q) := fun q =>
      BI.and_intro (Complete.trans (le q) (sub q)) (Complete.trans (step q) (m sub q))
    exact fun q => Complete.trans (h.mono inside q) (h.advance C (rules_le h.mono Y) q)
  · rintro ⟨mono, hr⟩
    refine ⟨mono, ?_⟩
    intro C cl
    have sub : FP.Below (saturated K C) C :=
      FP.induct (F := fun X q => C q ∨ₙ K X q) (fun q => BI.or_elim Complete.refl (cl q))
    have h := hr (fun q => C q ∧ₙ F C q) C (fun _ => BI.and_elim_l) (fun _ => BI.and_elim_r)
    exact fun q => Complete.trans (h q) (m sub q)

#print axioms compatible_iff_weakRespect
end Paper
end Noel.Canon
