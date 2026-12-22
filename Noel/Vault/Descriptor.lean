import Noel.Ghost.Ownership

/-! Positivity belongs to the syntax of an ownership operation. Its backing
algebra is selected only after the type of its payloads is fixed. -/
namespace Noel.Vault
open RA Ghost

/-- Each symbol has a small type of recursively supplied arguments.
The type of backing resources is deliberately absent. -/
structure Signature where
  Symbol : Type
  Arg : Symbol → Type

def Signature.sum (s t : Signature) : Signature where
  Symbol := s.Symbol ⊕ t.Symbol
  Arg := Sum.elim s.Arg t.Arg

/-- Only the extension's input language. Ordinary clients keep using
semantic assertions. The final store continues to use Vault.Formula. -/
inductive Desc (B : Type) (s : Signature) where
  | pure (p : Prop)
  | base (b : B)
  | conj (p q : Desc B s)
  | disj (p q : Desc B s)
  | sep (p q : Desc B s)
  | wand (p q : Desc B s)
  | persist (p : Desc B s)
  | all (p : Nat → Desc B s)
  | ex (p : Nat → Desc B s)
  | inv (N : Namespace) (p : Desc B s)
  | saved (n : Nat) (p : Nat → Desc B s)
  | atom (op : s.Symbol) (arguments : s.Arg op → Desc B s)

abbrev Emitter (s : Signature) (D U : Type) := (a : s.Symbol) → (s.Arg a → D) → U

def combine {s t : Signature} {D U : Type} (l : Emitter s D U) (r : Emitter t D U) :
    Emitter (s.sum t) D U
  | .inl a => l a
  | .inr a => r a

/-- Compile after choosing U. In particular, U can contain a graph
whose keys are entire descriptors. -/
structure Backend (B : Type) (s : Signature) (U : Type) [RA B] [RA U] where
  first : SubG B U
  emit : Emitter s (Desc B s) U

namespace Backend
variable {B U : Type} [RA B] [RA U] {s : Signature} (b : Backend B s U)

def compile : Desc B s → Vault.Formula U
  | .pure p => .pure p
  | .base x => .own (b.first.put x)
  | .conj p q => .conj (compile p) (compile q)
  | .disj p q => .disj (compile p) (compile q)
  | .sep p q => .sep (compile p) (compile q)
  | .wand p q => .wand (compile p) (compile q)
  | .persist p => .persist (compile p)
  | .all p => .all fun n => compile (p n)
  | .ex p => .ex fun n => compile (p n)
  | .inv N p => .inv N (compile p)
  | .saved n p => .saved n (fun i => compile (p i))
  | .atom tag args => .own (b.emit tag args)

abbrev meaning (d : Desc B s) : Assertion (Vault.Res U) :=
  (Vault.vault U).denote (b.compile d)

/-- This instance is scoped to the chosen presentation and code. -/
scoped instance represented (d : Desc B s) :
    (Vault.vault U).Rep (b.meaning d) := ⟨b.compile d, rfl⟩

end Backend

end Noel.Vault
