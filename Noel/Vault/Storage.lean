import Noel.Vault.Representation

/-! A provider chooses a representation at allocation. The code stays
existentially bound together with a persistent two-way conversion. Only the
denotation of the code enters the store. -/
namespace Noel.Vault
open Connectives
open scoped Noel.Logic

variable {s : Ghost.Signature}

/-- An exact representation can be used with any source of information. -/
theorem weaken {P H K : iProp s} [p : Storable P H] (h : K ⊢ₙ H) : Storable P K :=
  ⟨Complete.trans h p.choose⟩

instance (priority := low) fromSelf (P : iProp s) [Storable P] : Storable P P :=
  weaken (H := emp) Affine.drop

/-- Any boxed assertion can stay in the converter while the table stores truth. -/
instance fromBox (P : iProp s) : Storable (box P) (box P) where
  choose := by
    apply BI.witness (.pure True)
    intro r h
    have hbox : (box P).holds (coreOf r) := ⟨trivial,Persistence.idem (P := P) r h.2⟩
    refine ⟨trivial, ?_, ?_⟩
    · exact BI.wand_intro (P := box P) (Q := box P) (BI.pure_intro trivial) _ hbox
    · exact BI.wand_intro (P := box P)
        (BI.entails_trans (BI.sep_right (Affine.drop (P := Connectives.pure True))) BI.sep_emp.mp)
        _ hbox

/-- Combine two independent conversions without consuming either payload. -/
theorem codec_sep (P Q : iProp s) (c1 c2 : Formula s) :
    codec P c1 ∗ₙ codec Q c2 ⊢ₙ codec (P ∗ₙ Q) (.sep c1 c2) := by
  let A1 : iProp s := (P -∗ₙ denote c1) ∧ₙ (denote c1 -∗ₙ P)
  let A2 : iProp s := (Q -∗ₙ denote c2) ∧ₙ (denote c2 -∗ₙ Q)
  let D1 : iProp s := denote c1
  let D2 : iProp s := denote c2
  let F : iProp s := (P ∗ₙ Q) -∗ₙ (D1 ∗ₙ D2)
  let B : iProp s := (D1 ∗ₙ D2) -∗ₙ (P ∗ₙ Q)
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

instance fromSep {P Q H K : iProp s} [p : Storable P H] [q : Storable Q K] :
    Storable (P ∗ₙ Q) (H ∗ₙ K) where
  choose := by
    refine Complete.trans (BI.sep_mono p.choose q.choose) ?_
    refine Complete.trans (BI.some_sep (codec P) (codec Q)) (BI.some_elim ?_)
    rintro ⟨c,d⟩
    exact BI.witness (.sep c d) (codec_sep P Q c d)

private theorem mapLeft {P D Q : iProp s} :
    (P -∗ₙ D) ⊢ₙ (P ∨ₙ Q) -∗ₙ (D ∨ₙ Q) :=
  BI.wand_intro (Complete.trans BI.sep_or_left (BI.or_elim
    (BI.or_left (BI.wand_elim Complete.refl))
    (BI.or_right (Complete.trans BI.sep_and_affine BI.and_elim_r))))

/-- When initializing a sum in its left state, only that state can supply
a dynamic representation. The other state needs a fixed representation. -/
instance fromLeft {P Q : iProp s} [p : Storable P P] [Storable Q] :
    Storable (P ∨ₙ Q) P where
  choose := by
    refine Complete.trans p.choose (BI.some_elim ?_)
    intro c
    apply BI.witness (.disj c (codeOf Q))
    unfold codec
    rw [denote, codeOf_spec]
    exact BI.and_intro BI.and_elim_l (Complete.trans BI.and_elim_r
      (Persistence.mono (BI.and_intro (Complete.trans BI.and_elim_l mapLeft)
        (Complete.trans BI.and_elim_r mapLeft))))

/-- The initializer pays for P exactly once. Persistence lets us retain
the conversion that was chosen in its presence. -/
theorem pack {P H : iProp s} [p : Storable P H] (init : H ⊢ₙ P) :
    H ⊢ₙ someOf fun c => codec P c ∗ₙ denote c := by
  intro r h
  obtain ⟨_,⟨c,rfl⟩,hc⟩ := p.choose r h
  have together : (codec P c ∗ₙ P).holds r :=
    ⟨coreOf r,r,by change Extends (RA.op (RA.core r.val) r.val) r.val
                   rw [RA.core_left]
                   exact extends_refl _,
      ⟨trivial,Persistence.idem (P := (P -∗ₙ denote c) ∧ₙ (denote c -∗ₙ P)) r hc.2⟩,init r h⟩
  have convert : codec P c ∗ₙ P ⊢ₙ codec P c ∗ₙ denote c := by
    refine Complete.trans (BI.sep_left (BI.box_dup _)) ?_
    rw [BI.assoc]
    exact BI.sep_right (BI.wand_elim (Complete.trans (BI.box_elim _) BI.and_elim_l))
  exact ⟨_,⟨c,rfl⟩,convert r together⟩

end Noel.Vault
