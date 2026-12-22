import Noel.Vault.Update

/-! Vary the masks on two branches and duplicate or interchange the parameter.
The pointwise concrete dictionary must agree with the whole-fiber construction. -/
namespace Noel.Tests.Updates
open Iris.Std Noel.Fiber
open scoped Noel.Logic

def pick (b : Bool) : CoPset := if b then ⊤ else ∅

theorem changes : pick ∘ Bool.not ≠ pick :=
  fun eq => CoPset.top_ne_empty (congrFun eq false)

variable {R U : Type} [RA R] (S : Vault.Store U R)

theorem swap (P : Pred Bool (Assertion R)) :
    letI := S.updates
    pull Bool.not ((masked (Assertion R)).run pick (fun _ => ∅) P) =
      S.indexed.run (pick ∘ Bool.not) (fun _ => ∅) (pull Bool.not P) := by
  letI := S.updates
  rw [S.indexed_eq]
  exact S.indexed.subst Bool.not _ _ _

theorem reserve (P : Pred Bool (Assertion R)) :
    Below P (S.indexed.run pick (fun _ => ∅)
        (S.indexed.run (fun _ => ∅) pick Connectives.emp ∗ₙ P)) := by
  letI := S.updates
  exact fun b => MaskedUpdate.reserve (LawfulSet.empty_subset (s := pick b))

end Noel.Tests.Updates
