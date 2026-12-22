import Studies.Modularity.Ownership

/-! Positivity belongs to the syntax of an ownership operation. Its backing
algebra is selected only after the type of its payloads is fixed. -/
namespace Noel.Study
open RA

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

/-- A resource using its parameter in negative position. A fragment is
a graph. Validity requires that the graph have at most one member. -/
@[ext] structure Agreement (D : Type) where
  mem : D → Prop

namespace Agreement
variable {D : Type}

def single (d : D) : Agreement D := ⟨fun a => a = d⟩

instance : RA (Agreement D) where
  unit := ⟨fun _ => False⟩
  op x y := ⟨fun d => x.mem d ∨ y.mem d⟩
  valid x := ∀ a b, x.mem a → x.mem b → a = b
  core x := x
  assoc _ _ _ := Agreement.ext (funext fun _ => propext or_assoc)
  comm _ _ := Agreement.ext (funext fun _ => propext or_comm)
  unit_r _ := Agreement.ext (funext fun _ => or_false _)
  unit_ok := fun _ _ h => h.elim
  valid_left h := fun a b ha hb => h a b (.inl ha) (.inl hb)
  core_left _ := Agreement.ext (funext fun _ => or_self _)
  core_idem _ := rfl
  core_mono _ b := ⟨b,rfl⟩

theorem single_ok (a : D) : valid (single a) := fun _ _ h k => h.trans k.symm

theorem unique {a b : D} (v : valid (op (single a) (single b))) : a = b :=
  v a b (.inl rfl) (.inr rfl)

end Agreement

end Noel.Study
