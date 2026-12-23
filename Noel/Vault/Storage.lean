import Noel.Vault.Representation

/-! A provider chooses a representation at allocation. The code stays
existentially bound together with a persistent two-way conversion. Only the
denotation of the code enters the store. -/
namespace Noel.Vault
open Connectives
open scoped Noel.Logic

variable {s : Ghost.Signature}

/-- Change the support to any assertion entailing the original one. -/
theorem weaken {P H K : iProp s} [p : Storable P H] (h : K ⊢ₙ H) : Storable P K :=
  ⟨Complete.trans h p.choose⟩

/-- A name chosen at the unit is available under any hypothesis. -/
instance (priority := low) fromExact {P H : iProp s} [Storable P] : Storable P H :=
  weaken (H := emp) BIAffine.drop

/-- Any boxed assertion can stay in the converter while the table stores truth. -/
instance fromBox (P : iProp s) : Storable (box P) (box P) where
  choose := by
    apply BI.witness (.pure True)
    intro r h
    have hbox : (box P).holds (coreOf r) := ⟨trivial,Persistence.idem (P := P) r h.2⟩
    refine ⟨trivial, ?_, ?_⟩
    · exact BI.wand_intro (P := box P) (Q := box P) (BI.pure_intro trivial) _ hbox
    · exact BI.wand_intro (P := box P)
        (BI.entails_trans (BI.sep_right (BIAffine.drop (P := Connectives.pure True))) BI.sep_emp.mp)
        _ hbox

private theorem mapBox {U V : iProp s} :
    Persistence.keep (U -∗ₙ V) ⊢ₙ box U -∗ₙ box V :=
  BI.wand_intro (BI.and_intro BIAffine.drop (Complete.trans (BI.sep_right BI.and_elim_r)
    (Complete.trans (BI.keep_sep _ _) (Persistence.mono (BI.wand_elim Complete.refl)))))

instance storeBox {P H : iProp s} [p : Storable P H] : Storable (box P) H where
  choose := by
    refine Complete.trans p.choose (BI.some_elim fun c => BI.witness (.persist c) ?_)
    unfold codec
    rw [denote]
    refine BI.and_intro BIAffine.drop (Complete.trans BI.and_elim_r ?_)
    refine Complete.trans Persistence.idem (Persistence.mono (BI.and_intro ?_ ?_))
    · exact Complete.trans (Persistence.mono BI.and_elim_l) mapBox
    · exact Complete.trans (Persistence.mono BI.and_elim_r) mapBox

/-- Both operands can use the same evidence to choose their persistent
conversions. Only the conversions are combined here. No payload is copied.
The map must work for arbitrary future inputs, in both directions. -/
theorem combine {P Q H : iProp s} [p : Storable P H] [q : Storable Q H]
    (op : iProp s → iProp s → iProp s) (code : Formula s → Formula s → Formula s)
    (read : ∀ c d, denote (code c d) = op (denote c) (denote d))
    (map : ∀ {U V X Y : iProp s},
      ((U -∗ₙ X) ∧ₙ (X -∗ₙ U)) ∗ₙ ((V -∗ₙ Y) ∧ₙ (Y -∗ₙ V)) ⊢ₙ
        op U V -∗ₙ op X Y) :
    Storable (op P Q) H where
  choose := by
    intro r h
    obtain ⟨_,⟨c,rfl⟩,hc⟩ := p.choose r h
    obtain ⟨_,⟨d,rfl⟩,hd⟩ := q.choose r h
    refine ⟨_,⟨code c d,rfl⟩,?_⟩
    unfold codec
    rw [read]
    let C := (P -∗ₙ denote c) ∧ₙ (denote c -∗ₙ P)
    let D := (Q -∗ₙ denote d) ∧ₙ (denote d -∗ₙ Q)
    have pair := BI.keep_and_sep C D r (Persistence.conj (P := C) (Q := D) r ⟨hc.2,hd.2⟩)
    refine ⟨trivial,Persistence.mono (P := C ∗ₙ D) (BI.and_intro map ?_) r pair⟩
    exact Complete.trans (BI.sep_mono (BI.and_intro BI.and_elim_r BI.and_elim_l)
      (BI.and_intro BI.and_elim_r BI.and_elim_l)) map

instance storeSep {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable (P ∗ₙ Q) H :=
  combine Connectives.sep Formula.sep (fun _ _ => rfl)
    (BI.wand_intro (Complete.trans BI.sep_perm4 (BI.sep_mono
      (BI.wand_elim BI.and_elim_l) (BI.wand_elim BI.and_elim_l))))

instance storeAnd {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable (P ∧ₙ Q) H :=
  combine Connectives.and Formula.conj (fun _ _ => rfl)
    (BI.wand_intro (BI.and_intro
      (Complete.trans (BI.sep_mono (Complete.trans BI.sep_and_affine BI.and_elim_l)
        BI.and_elim_l) (BI.wand_elim BI.and_elim_l))
      (Complete.trans (BI.sep_mono (Complete.trans BI.sep_and_affine BI.and_elim_r)
        BI.and_elim_r) (BI.wand_elim BI.and_elim_l))))

instance storeOr {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable (P ∨ₙ Q) H :=
  combine Connectives.or Formula.disj (fun _ _ => rfl)
    (BI.wand_intro (Complete.trans BI.sep_or_left (BI.or_elim
      (BI.or_left (BI.wand_elim (Complete.trans BI.sep_and_affine
        (Complete.trans BI.and_elim_l BI.and_elim_l))))
      (BI.or_right (BI.wand_elim (Complete.trans BI.sep_and_affine
        (Complete.trans BI.and_elim_r BI.and_elim_l)))))))

instance storeWand {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable (P -∗ₙ Q) H := by
  apply combine Connectives.wand Formula.wand (fun _ _ => rfl)
  intro U V X Y
  apply BI.wand_intro
  apply BI.wand_intro
  refine Complete.trans (Complete.trans BI.sep_assoc_l (BI.sep_right BI.sep_symm)) ?_
  refine Complete.trans BI.sep_perm4 ?_
  refine Complete.trans (BI.sep_left (BI.wand_elim BI.and_elim_r)) ?_
  rw [BI.sep_mid, BI.comm (P := U) (Q := U -∗ₙ V)]
  exact Complete.trans (BI.sep_right (BI.wand_elim Complete.refl)) (BI.wand_elim BI.and_elim_l)

instance fromSep {P Q H K : iProp s} [Storable P H] [Storable Q K] :
    Storable (P ∗ₙ Q) (H ∗ₙ K) :=
  @storeSep s P Q _ (weaken (H := H) (Complete.trans BI.sep_and_affine BI.and_elim_l))
    (weaken (H := K) (Complete.trans BI.sep_and_affine BI.and_elim_r))

instance fromAnd {P Q H K : iProp s} [Storable P H] [Storable Q K] :
    Storable (P ∧ₙ Q) (H ∧ₙ K) :=
  @storeAnd s P Q _ (weaken (H := H) BI.and_elim_l) (weaken (H := K) BI.and_elim_r)

/-- Use a common source for the whole family. The chosen function
covers every index, including witnesses introduced on a later close. -/
theorem quantify {P : Nat → iProp s} {H : iProp s} [p : ∀ n, Storable (P n) H]
    (op : (Nat → iProp s) → iProp s) (code : (Nat → Formula s) → Formula s)
    (read : ∀ c, denote (code c) = op (fun n => denote (c n)))
    (map : ∀ {U V : Nat → iProp s}, all (fun n => U n -∗ₙ V n) ⊢ₙ op U -∗ₙ op V) :
    Storable (op P) H where
  choose := by
    intro r h
    have pick (n : Nat) : ∃ c, (codec (P n) c).holds r := by
      obtain ⟨_,⟨c,rfl⟩,hc⟩ := (p n).choose r h
      exact ⟨c,hc⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice pick
    refine ⟨_,⟨code c,rfl⟩,?_⟩
    unfold codec
    rw [read]
    refine ⟨trivial,?_,?_⟩
    · apply map (coreOf r)
      rintro _ ⟨n,rfl⟩
      exact (hc n).2.1
    · apply map (coreOf r)
      rintro _ ⟨n,rfl⟩
      exact (hc n).2.2

instance storeAll {P : Nat → iProp s} {H : iProp s} [∀ n, Storable (P n) H] :
    Storable (all P) H :=
  quantify all Formula.all (fun _ => rfl)
    (BI.wand_intro (BI.all_intro fun n => Complete.trans
      (BI.sep_right (BI.all_elim n)) (BI.wand_elim (BI.all_elim n))))

instance storeEx {P : Nat → iProp s} {H : iProp s} [∀ n, Storable (P n) H] :
    Storable (someOf P) H :=
  quantify someOf Formula.ex (fun _ => rfl)
    (BI.wand_intro (Complete.trans (BI.sep_some_left _ _) (BI.some_elim fun n =>
      Complete.trans (BI.wand_elim (BI.all_elim n)) (BI.some_intro n))))

/-- A simultaneous family of initial facts can supply each conversion.
An existential support would give evidence for just one index. -/
instance fromAll {P H : Nat → iProp s} [∀ n, Storable (P n) (H n)] :
    Storable (all P) (all H) :=
  @storeAll s P _ fun n => weaken (H := H n) (BI.all_elim n)

instance fromAllEx {P H : Nat → iProp s} [∀ n, Storable (P n) (H n)] :
    Storable (someOf P) (all H) :=
  @storeEx s P _ fun n => weaken (H := H n) (BI.all_elim n)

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
