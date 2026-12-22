import Noel.Vault.Formula
import Noel.Core.BI

namespace Noel
open Iris.Std Connectives
open scoped Noel.Logic
open Noel.Vault

/-- The concrete RA will supply these four ownership operations. -/
structure Vault (U A : Type) where
  own : U → A
  handle : Pos → Formula U → A
  saved : Nat → (Nat → Formula U) → A
  authority : List (Pos × Formula U) → A

namespace Vault
variable {U A : Type} [BI A] [Persistence A] (V : Vault U A)

def token (N : Namespace) (c : Formula U) : A :=
  someOf fun i => Connectives.pure (i ∈ nclose N) ∗ₙ V.handle i c

def denote : Formula U → A
  | .pure p => (Connectives.pure p)
  | .own x => V.own x
  | .conj p q => (denote p ∧ₙ denote q)
  | .disj p q => (denote p ∨ₙ denote q)
  | .sep p q => (denote p ∗ₙ denote q)
  | .wand p q => (denote p -∗ₙ denote q)
  | .persist p => box (denote p)
  | .all p => all fun n => denote (p n)
  | .ex p => someOf fun n => denote (p n)
  | .inv N p => V.token N p
  | .saved name p => V.saved name p

/-- This is data. A handle retains the dictionary chosen at allocation. -/
class Rep (P : A) where
  code : Formula U
  correct : V.denote code = P

/-- Reuse the selected code when rewriting its meaning. Equality of the
meanings of two independently inferred codes gives no code equality. -/
@[instance_reducible] def Rep.transport {V : Vault U A} {P Q : A} (r : V.Rep P) (h : P = Q) : V.Rep Q :=
  ⟨r.code, r.correct.trans h⟩

def inv (N : Namespace) (P : A) [r : V.Rep P] : A :=
  V.token N r.code

theorem inv_transport (N : Namespace) {P Q : A} (r : V.Rep P) (h : P = Q) :
    V.inv N P (r := r) = V.inv N Q (r := r.transport h) := rfl

instance repPure (p : Prop) : V.Rep (Connectives.pure p) :=
  ⟨.pure p, rfl⟩

instance repOwn (x : U) : V.Rep (V.own x) :=
  ⟨.own x, rfl⟩

instance repSaved (name : Nat) (p : Nat → Formula U) : V.Rep (V.saved name p) :=
  ⟨.saved name p, rfl⟩

instance repAnd {P Q : A} [p : V.Rep P] [q : V.Rep Q] : V.Rep (P ∧ₙ Q) :=
  ⟨.conj p.code q.code, by simp only [denote, p.correct, q.correct]⟩

instance repOr {P Q : A} [p : V.Rep P] [q : V.Rep Q] : V.Rep (P ∨ₙ Q) :=
  ⟨.disj p.code q.code, by simp only [denote, p.correct, q.correct]⟩

instance repSep {P Q : A} [p : V.Rep P] [q : V.Rep Q] : V.Rep (P ∗ₙ Q) :=
  ⟨.sep p.code q.code, by simp only [denote, p.correct, q.correct]⟩

instance repWand {P Q : A} [p : V.Rep P] [q : V.Rep Q] : V.Rep (P -∗ₙ Q) :=
  ⟨.wand p.code q.code, by simp only [denote, p.correct, q.correct]⟩

instance repPersist {P : A} [p : V.Rep P] : V.Rep (box P) :=
  ⟨.persist p.code, by simp only [denote, p.correct]⟩

/-- A handle with a chosen code is itself a finite descriptor. -/
instance repToken (N : Namespace) (c : Formula U) : V.Rep (V.token N c) :=
  ⟨.inv N c, rfl⟩

instance repInv (N : Namespace) (P : A) [p : V.Rep P] : V.Rep (V.inv N P) :=
  ⟨.inv N p.code, rfl⟩

instance repAll {P : Nat → A} [p : ∀ n, V.Rep (P n)] : V.Rep (all P) :=
  ⟨.all (fun n => (p n).code), by
    rw [denote]
    have h : (fun n => V.denote (p n).code) = P := funext fun n => (p n).correct
    rw [h]⟩

instance repEx {P : Nat → A} [p : ∀ n, V.Rep (P n)] : V.Rep (someOf P) :=
  ⟨.ex (fun n => (p n).code), by
    rw [denote]
    have h : (fun n => V.denote (p n).code) = P := funext fun n => (p n).correct
    rw [h]⟩

end Vault
end Noel
