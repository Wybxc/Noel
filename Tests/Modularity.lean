import Examples.HeapLang.Linked
import Tests.HeapLang.Semantics

namespace Noel.Tests.Modularity
open HeapLang

/-- The descriptor realizer rejects a mismatched zero-entry equation
even for a recursive family that need not terminate. -/
theorem wrongBase {ρ : Code} {f : Nat} {a : Val}
    (bad : ρ f a 0 = some (.ret 1)) (next : Nat → Nat) :
    ¬ (∀ n, ρ f a (.nat n) = some (Landin.rhs next a n)) := by
  intro h
  have eq := bad.symm.trans (h 0)
  cases eq

def missing : Expr := .call (.closure 99 .unit) 0

theorem missingChild (s : State) : ¬ (lang (Linked.code id)).Reducible missing s :=
  HeapLang.Tests.unresolved s 99 0 .unit rfl

/-- Even an unconstrained parent result does not permit a stuck child. -/
theorem stuckChild (s : State) :
    ¬ (lang (Linked.code id)).Safe (.fork missing) s (fun _ => True) := by
  intro h
  have r : (lang (Linked.code id)).Reach [.fork missing] s [.ret .unit,missing] s :=
    .more .refl (.schedule [] [] Step.fork)
  rcases h.progress r missing (by simp) with ⟨v,hv⟩ | step
  · cases hv
  · exact missingChild s step

end Noel.Tests.Modularity
