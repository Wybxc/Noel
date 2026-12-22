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
private theorem pure_true_eq_emp {A : Type} [BI A] [Affine A] :
    (Connectives.pure True : A) = emp :=
  Complete.antisymm (Affine.drop (P := Connectives.pure True)) (BI.pure_intro trivial)

private theorem box_persistent {A : Type} [BI A] [Persistence A] (P : A) :
    box P ⊢ₙ Persistence.keep (box P) := by
  have h1 : box P ⊢ₙ Persistence.keep emp :=
    Complete.trans BI.and_elim_l Persistence.unit
  have h2 : box P ⊢ₙ Persistence.keep (Persistence.keep P) :=
    Complete.trans BI.and_elim_r Persistence.idem
  exact Complete.trans (BI.and_intro h1 h2) Persistence.conj

theorem packBox [Affine A] (P : A) :
    box P ⊢ₙ V.codec (box P) (.pure True) ∗ₙ V.denote (.pure True) := by
  let H : A := box P
  let B : A := Connectives.pure True -∗ₙ H
  have hA : (H -∗ₙ Connectives.pure True) = (Connectives.pure True : A) := by
    apply Complete.antisymm
    · exact BI.pure_intro trivial
    · exact BI.wand_intro (BI.pure_intro trivial)
  have hB1 : B ⊢ₙ H :=
    Complete.trans BI.sep_emp.mpr
      (Complete.trans (BI.sep_mono Complete.refl (BI.pure_intro trivial))
        (BI.wand_elim Complete.refl))
  have hB2 : H ⊢ₙ B := by
    apply BI.wand_intro
    exact Complete.trans (BI.sep_right (Affine.drop (P := Connectives.pure True))) BI.sep_emp.mp
  have hB : B = H := Complete.antisymm hB1 hB2
  have hBox : H ⊢ₙ emp ∧ₙ Persistence.keep H :=
    BI.and_intro BI.and_elim_l (box_persistent P)
  have hX : ((H -∗ₙ Connectives.pure True) ∧ₙ
      (Connectives.pure True -∗ₙ H)) = H := by
    dsimp only [B] at hB
    rw [hA, hB, pure_true_eq_emp]
    apply Complete.antisymm
    · exact BI.and_elim_r
    · exact BI.and_intro BI.and_elim_l Complete.refl
  unfold codec denote
  rw [show ((box P -∗ₙ Connectives.pure True) ∧ₙ
      (Connectives.pure True -∗ₙ box P)) = H from hX]
  rw [pure_true_eq_emp]
  exact Complete.trans hBox BI.sep_emp.mpr

instance storableBox [Affine A] (P : A) : V.Storable (box P) where
  pack := BI.witness (.pure True) (V.packBox P)

/-- Pair two chosen codes and their reusable conversions. -/
theorem packSep [Affine A] (P Q : A) :
    V.withCode P V.denote ∗ₙ V.withCode Q V.denote ⊢ₙ V.withCode (P ∗ₙ Q) V.denote := by
  refine Complete.trans (BI.some_sep
    (fun c => V.codec P c ∗ₙ V.denote c)
    (fun c => V.codec Q c ∗ₙ V.denote c)) ?_
  apply BI.some_elim
  rintro ⟨c1, c2⟩
  refine Complete.trans ?_ (BI.some_intro (Formula.sep c1 c2))
  change (V.codec P c1 ∗ₙ V.denote c1) ∗ₙ (V.codec Q c2 ∗ₙ V.denote c2) ⊢ₙ
    V.codec (P ∗ₙ Q) (Formula.sep c1 c2) ∗ₙ (V.denote c1 ∗ₙ V.denote c2)
  refine Complete.trans (BI.sep_perm4
    (P := V.codec P c1) (Q := V.codec Q c2)
    (R := V.denote c1) (S := V.denote c2)) ?_
  apply BI.sep_mono ?_ Complete.refl
  dsimp only [codec]
  let A1 : A := (P -∗ₙ V.denote c1) ∧ₙ (V.denote c1 -∗ₙ P)
  let A2 : A := (Q -∗ₙ V.denote c2) ∧ₙ (V.denote c2 -∗ₙ Q)
  let D1 : A := V.denote c1
  let D2 : A := V.denote c2
  let F : A := (P ∗ₙ Q) -∗ₙ (D1 ∗ₙ D2)
  let B : A := (D1 ∗ₙ D2) -∗ₙ (P ∗ₙ Q)
  change box A1 ∗ₙ box A2 ⊢ₙ box (F ∧ₙ B)
  have hC1W1 : box A1 ⊢ₙ Persistence.keep (P -∗ₙ D1) :=
    Complete.trans BI.and_elim_r (Persistence.mono BI.and_elim_l)
  have hC2W2 : box A2 ⊢ₙ Persistence.keep (Q -∗ₙ D2) :=
    Complete.trans BI.and_elim_r (Persistence.mono BI.and_elim_l)
  have hC1W1' : box A1 ⊢ₙ Persistence.keep (D1 -∗ₙ P) :=
    Complete.trans BI.and_elim_r (Persistence.mono BI.and_elim_r)
  have hC2W2' : box A2 ⊢ₙ Persistence.keep (D2 -∗ₙ Q) :=
    Complete.trans BI.and_elim_r (Persistence.mono BI.and_elim_r)
  have hF_ent : (P -∗ₙ D1) ∗ₙ (Q -∗ₙ D2) ⊢ₙ F := by
    apply BI.wand_intro
    refine Complete.trans (BI.sep_perm4 (P := P -∗ₙ D1) (Q := P)
      (R := Q -∗ₙ D2) (S := Q)) ?_
    exact BI.sep_mono
      (BI.wand_elim (Q := P) (T := D1) Complete.refl)
      (BI.wand_elim (Q := Q) (T := D2) Complete.refl)
  have hB_ent : (D1 -∗ₙ P) ∗ₙ (D2 -∗ₙ Q) ⊢ₙ B := by
    apply BI.wand_intro
    refine Complete.trans (BI.sep_perm4 (P := D1 -∗ₙ P) (Q := D1)
      (R := D2 -∗ₙ Q) (S := D2)) ?_
    exact BI.sep_mono
      (BI.wand_elim (Q := D1) (T := P) Complete.refl)
      (BI.wand_elim (Q := D2) (T := Q) Complete.refl)
  have hKeepF : box A1 ∗ₙ box A2 ⊢ₙ Persistence.keep F :=
    Complete.trans
      (Complete.trans (BI.sep_mono hC1W1 hC2W2) (BI.keep_sep _ _))
      (Persistence.mono hF_ent)
  have hKeepB : box A1 ∗ₙ box A2 ⊢ₙ Persistence.keep B :=
    Complete.trans
      (Complete.trans (BI.sep_mono hC1W1' hC2W2') (BI.keep_sep _ _))
      (Persistence.mono hB_ent)
  have hKeep : box A1 ∗ₙ box A2 ⊢ₙ Persistence.keep (F ∧ₙ B) :=
    Complete.trans (BI.and_intro hKeepF hKeepB) Persistence.conj
  exact Complete.trans (BI.and_intro (Affine.drop) hKeep) Complete.refl

instance storableSep [Affine A] {P Q : A} [p : V.Storable P] [q : V.Storable Q] :
    V.Storable (P ∗ₙ Q) where
  pack := Complete.trans (BI.sep_mono p.pack q.pack) (V.packSep P Q)

end Noel.Vault
