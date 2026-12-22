import Examples.Counter
import Examples.Landin

namespace Noel.Tests.Modularity
open Shared Cell Iris.Std Iris.BI Noel.Carol
open scoped Noel.Carol.Local

/- A worker cannot discharge the other worker's precondition. The child's
ticket is also gone from the parent after the successful tactic. -/
section
open Shared.Counter
variable [m : Model] [Ghost.InG resources Contribution Memory] [p : Program] {tag : Nat}

closed (world p.code) where
  example (code : p.code tag 0 = some (loop tag)) :
      shared ∗ ticket true ∗ ticket false ⊢
        WP (race tag) { v => ⌜1 ≤ v ∧ v ≤ 2⌝ } := by
    unfold race
    iintro ⟨#Hs,Ht,Hf⟩
    fail_if_success wp_apply (child code) using [Hf] as z _
    fail_if_success wp_apply (child code) using [] as z _
    wp_apply (child code) using [Ht] as z _
    fail_if_success iclear Ht
    fail_if_success wp_apply (worker true code) using [Hf] as v _
    wp_apply (worker false code) using [Hf] as v ⟨%h,_⟩
    ipureintro
    exact h
end

/-- It is impossible to supply a mismatched zero-entry equation to the
descriptor realizer, even for a recursive family that need not terminate. -/
theorem wrongBase {ρ : Code} {f : Nat} (bad : ρ f 0 = some (.ret 1)) (next : Nat → Nat) :
    ¬ (∀ n, ρ f n = some (Landin.rhs next n)) := by
  intro h
  have eq := bad.symm.trans (h 0)
  cases eq

/-- The call in the child position is unresolved in this actual environment. -/
theorem missingChild (s : Nat) :
    ¬ (lang (Counter.table 0)).Reducible (.call 1 0) s :=
  unresolved (by simp [Counter.table])

/-- Even an unconstrained parent result does not permit a stuck child. -/
theorem stuckChild (s : Nat) :
    ¬ (lang (Counter.table 0)).Safe (.fork (.call 1 0)) s (fun _ => True) := by
  intro h
  have r : (lang (Counter.table 0)).Reach [.fork (.call 1 0)] s [.ret 0,.call 1 0] s :=
    .more .refl (.schedule [] [] Step.fork)
  rcases h.progress r (.call 1 0) (by simp) with ⟨v,hv⟩ | step
  · cases hv
  · exact missingChild s step

end Noel.Tests.Modularity
