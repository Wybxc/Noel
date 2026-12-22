import Noel.Canon.Closure

/-! Close a productive recursive group into ordinary specifications. -/
namespace Noel.Canon
open scoped Noel.Logic
variable {L : Language} {A I : Type} [BI A] [MaskedUpdate A]
variable (w : World L A)

/-- Use the pre-fixed family sat ∧ stepWP sat, then coinduct. -/
theorem sound (S : Family L A) (h : FP.Below S (stepWP w (sat w S))) :
    FP.Below S (FP.greatest (stepWP w)) := by
  sorry -- GAP G1

theorem wp_group (d : I → Entry L A)
    (body : ∀ i, (d i).pre ⊢ₙ stepWP w (Canon.sat w (Canon.seed d)) (d i).query)
    (i : I) :
    (d i).pre ⊢ₙ wp w (d i).query.mask (d i).query.expr (d i).query.post := by
  have h : FP.Below (Canon.seed d) (stepWP w (Canon.sat w (Canon.seed d))) := by
    intro q
    apply BI.sExists_elim
    rintro _ ⟨j, rfl, rfl⟩
    exact body j
  exact BI.entails_trans (BI.sExists_intro ⟨i, rfl, rfl⟩)
    (Canon.sound w (Canon.seed d) h (d i).query)

end Noel.Canon
