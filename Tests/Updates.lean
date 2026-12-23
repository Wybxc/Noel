import Noel.Vault.Update

/-! Vary the masks on two branches and duplicate or interchange the parameter.
The pointwise concrete dictionary must agree with the whole-fiber construction. -/
namespace Noel.Tests.Updates
open Jingle.Std Noel.Fiber
open scoped Noel.Logic

def pick (b : Bool) : CoPset := if b then ⊤ else ∅

theorem changes : pick ∘ Bool.not ≠ pick :=
  fun eq => CoPset.top_ne_empty (congrFun eq false)

variable {R U : Type} [RA R] (S : Vault.Store U R)

theorem swap (P : Pred Bool (Assertion R)) :
    letI := S.updates
    pull Bool.not (masked pick (fun _ => ∅) P) =
      worldShift (fun m => pull m S.pool) (pick ∘ Bool.not) (fun _ => ∅) (pull Bool.not P) := by
  letI := S.updates
  exact world_subst S.pool Bool.not pick (fun _ => ∅) P

theorem reserve (P : Pred Bool (Assertion R)) :
    letI := S.updates
    Below P (masked pick (fun _ => ∅)
        (masked (fun _ => ∅) pick Connectives.emp ∗ₙ P)) := by
  letI := S.updates
  exact fun b => BI.fupd_reserve (LawfulSet.empty_subset (s := pick b))

/-- After changing masks, composition retains exactly one spatial frame. -/
theorem compose (P R : Pred Bool (Assertion R)) :
    letI := S.updates
    masked pick (fun _ => ∅) (masked (fun _ => ∅) pick P) ∗ₙ R ⊢ₙ
      masked pick pick (P ∗ₙ R) := by
  letI := S.updates
  exact Complete.trans (BI.sep_mono_left masked_trans) masked_frame

end Noel.Tests.Updates
