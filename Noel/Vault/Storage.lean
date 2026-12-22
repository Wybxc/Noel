import Noel.Vault.Representation

/-! A provider chooses a representation at allocation. The code stays
existentially bound together with a persistent two-way conversion. Only the
denotation of the code enters the store. -/
namespace Noel.Vault
open Connectives
open scoped Noel.Logic

variable {U A : Type} [BI A] [Persistence A] (V : Vault U A)

/-- Both directions require a spatial argument. The reusable information
for interpreting this particular payload stays with the handle. -/
def codec (P : A) (c : Formula U) : A :=
  box ((P -∗ₙ V.denote c) ∧ₙ (V.denote c -∗ₙ P))

/-- Use the very same code for the conversion and the library's token. -/
def withCode (P : A) (token : Formula U → A) : A :=
  someOf fun c => V.codec P c ∗ₙ token c

/-- This is a capability of the initializer. It need not select one global
code for P. Opening and closing an existing handle never run this class. -/
class Storable (P : A) : Prop where
  pack : P ⊢ₙ V.withCode P V.denote

/-- Ordinary representations are a special case. -/
instance (priority := low) storableRep (P : A) [r : V.Rep P] : V.Storable P where
  pack := by
    apply BI.witness r.code
    unfold codec
    rw [r.correct]
    have id : emp ⊢ₙ P -∗ₙ P := BI.wand_intro BI.emp_sep.mp
    exact Complete.trans BI.emp_sep.mpr (BI.sep_left (BI.and_intro Complete.refl
      (Complete.trans Persistence.unit (Persistence.mono (BI.and_intro id id)))))

/-- Keep an already boxed assertion with the converter. Only truth is
stored. No occurrence of P needs to be quoted. -/
theorem packBox [Affine A] (P : A) :
    box P ⊢ₙ V.codec (box P) (.pure True) ∗ₙ V.denote (.pure True) := by
  sorry -- GAP S1

instance storableBox [Affine A] (P : A) : V.Storable (box P) where
  pack := BI.witness (.pure True) (V.packBox P)

/-- Pair two chosen codes and their reusable conversions. -/
theorem packSep [Affine A] (P Q : A) :
    V.withCode P V.denote ∗ₙ V.withCode Q V.denote ⊢ₙ V.withCode (P ∗ₙ Q) V.denote := by
  sorry -- GAP S2

instance storableSep [Affine A] {P Q : A} [p : V.Storable P] [q : V.Storable Q] :
    V.Storable (P ∗ₙ Q) where
  pack := Complete.trans (BI.sep_mono p.pack q.pack) (V.packSep P Q)

end Noel.Vault
