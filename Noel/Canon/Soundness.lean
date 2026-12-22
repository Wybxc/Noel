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
  rw [wp_eq]
  have h : FP.Below (seed d) (stepWP w (sat w (seed d))) :=
    (Fiber.existsAlong_adj _ _ _).mpr body
  exact (Fiber.existsAlong_adj _ _ _).mp (sound w (seed d) h) i

end Noel.Canon
