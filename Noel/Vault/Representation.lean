import Noel.Vault.Formula
import Iris.BI.Updates

namespace Noel
open Iris Iris.BI Iris.Std
open Noel.Vault

/-- The concrete RA will supply these four ownership operations. -/
structure Vault (U A : Type) where
  own : U → A
  handle : Pos → Formula U → A
  saved : Nat → (Nat → Formula U) → A
  authority : List (Pos × Formula U) → A

namespace Vault
variable {U A : Type} [BI A] (V : Vault U A)

def token (N : Namespace) (c : Formula U) : A :=
  iprop(∃ i, ⌜i ∈ nclose N⌝ ∗ V.handle i c)

def denote : Formula U → A
  | .pure p => iprop(⌜p⌝)
  | .own x => V.own x
  | .conj p q => iprop(denote p ∧ denote q)
  | .disj p q => iprop(denote p ∨ denote q)
  | .sep p q => iprop(denote p ∗ denote q)
  | .wand p q => iprop(denote p -∗ denote q)
  | .persist p => iprop(□ denote p)
  | .all p => iprop(∀ n, denote (p n))
  | .ex p => iprop(∃ n, denote (p n))
  | .inv N p => V.token N p
  | .saved name p => V.saved name p

/-- This is data. A handle retains the dictionary chosen at allocation. -/
class Rep (P : A) where
  code : Formula U
  correct : V.denote code = P

def inv (N : Namespace) (P : A) [r : V.Rep P] : A :=
  V.token N r.code

instance repPure (p : Prop) : V.Rep iprop(⌜p⌝) :=
  ⟨.pure p, rfl⟩

instance repOwn (x : U) : V.Rep (V.own x) :=
  ⟨.own x, rfl⟩

instance repSep {P Q : A} [p : V.Rep P] [q : V.Rep Q] : V.Rep iprop(P ∗ Q) :=
  ⟨.sep p.code q.code, by simp only [denote, p.correct, q.correct]⟩

instance repWand {P Q : A} [p : V.Rep P] [q : V.Rep Q] : V.Rep iprop(P -∗ Q) :=
  ⟨.wand p.code q.code, by simp only [denote, p.correct, q.correct]⟩

instance repPersist {P : A} [p : V.Rep P] : V.Rep iprop(□ P) :=
  ⟨.persist p.code, by simp only [denote, p.correct]⟩

instance repInv (N : Namespace) (P : A) [p : V.Rep P] : V.Rep (V.inv N P) :=
  ⟨.inv N p.code, rfl⟩

instance repEx {P : Nat → A} [p : ∀ n, V.Rep (P n)] : V.Rep iprop(∃ n, P n) :=
  ⟨.ex (fun n => (p n).code), by
    rw [denote]
    have h : (fun n => V.denote (p n).code) = P := funext fun n => (p n).correct
    rw [h]⟩

end Vault
end Noel
