import Iris.BI.Updates
import Iris.Std.Namespaces

/-! Only the storage boundary uses codes. A token points to a code,
never to the semantic assertion type. -/
namespace LaterFree
open Iris Iris.Std Iris.BI

/-- U is fixed before forming the invariant resource. -/
inductive Form (U : Type) where
  | pure (p : Prop)
  | own (x : U)
  | conj (p q : Form U)
  | disj (p q : Form U)
  | sep (p q : Form U)
  | wand (p q : Form U)
  | persist (p : Form U)
  | all (p : Nat → Form U)
  | ex (p : Nat → Form U)
  | inv (N : Namespace) (p : Form U)
  | saved (name : Nat) (p : Nat → Form U)

/-- The concrete RA will supply these four ownership operations. -/
structure Vault (U A : Type) where
  own : U → A
  handle : Pos → Form U → A
  saved : Nat → (Nat → Form U) → A
  authority : List (Pos × Form U) → A

namespace Vault
variable {U A : Type} [BI A] (V : Vault U A)

def token (N : Namespace) (c : Form U) : A :=
  iprop(∃ i, ⌜i ∈ nclose N⌝ ∗ V.handle i c)

def denote : Form U → A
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
  code : Form U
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

/-- The finite table is owned once. At each name the world contains either
the enabled token or the disabled token with its decoded body. -/
def wsat (en : CoPset → A) (dis : Pos → A) : A :=
  iprop(∃ t : List (Pos × Form U), ⌜(t.map Prod.fst).Nodup⌝ ∗ V.authority t ∗
    t.foldr (fun row acc =>
      iprop((en {row.1} ∨ dis row.1 ∗ V.denote row.2) ∗ acc)) BIBase.emp)

end Vault
end LaterFree
