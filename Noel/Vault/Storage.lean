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
    apply BI.exists_intro_trans (.pure True)
    unfold codec
    rw [denote]
    apply BI.intuitionistically_intro_intuitionistically
    exact BI.and_intro (BI.wand_intro (BI.pure_intro trivial))
      (BI.wand_intro BI.sep_elim_left)

instance storeBox {P H : iProp s} [p : Storable P H] : Storable (box P) H where
  choose := by
    refine Complete.trans p.choose (BI.exists_elim fun c => BI.exists_intro_trans (.persist c) ?_)
    unfold codec
    rw [denote]
    apply BI.intuitionistically_intro_intuitionistically
    simp only [BI.intuitionistically_into_persistently.to_eq]
    exact BI.and_intro
      (Complete.trans (Persistence.mono BI.and_elim_l) BI.persistently_wand)
      (Complete.trans (Persistence.mono BI.and_elim_r) BI.persistently_wand)

/-- Both operands can use the same evidence to choose their persistent
conversions. Only the conversions are combined here. No payload is copied.
The map must work for arbitrary future inputs, in both directions. -/
theorem combine {P Q H : iProp s} [p : Storable P H] [q : Storable Q H]
    (op : iProp s → iProp s → iProp s) (code : Formula s → Formula s → Formula s)
    (read : ∀ c d, denote (code c d) = op (denote c) (denote d))
    (map : ∀ {U V X Y : iProp s},
      BI.wandIff U X ∗ₙ BI.wandIff V Y ⊢ₙ
        op U V -∗ₙ op X Y) :
    Storable (op P Q) H where
  choose := by
    refine Complete.trans (BI.and_intro p.choose q.choose) ?_
    refine Complete.trans BI.and_exists_right.mp (BI.exists_elim fun c => ?_)
    refine Complete.trans BI.and_exists_left.mp (BI.exists_elim fun d => ?_)
    apply BI.exists_intro_trans (code c d)
    unfold codec
    rw [read]
    refine Complete.trans BI.and_sep_intuitionistically.mp ?_
    refine Complete.trans BI.intuitionistically_sep_mpr (BI.intuitionistically_mono ?_)
    exact BI.and_intro map
      (Complete.trans (BI.sep_mono BI.wandIff_sym.mp BI.wandIff_sym.mp) map)

instance storeSep {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable (P ∗ₙ Q) H :=
  combine Connectives.sep Formula.sep (fun _ _ => rfl)
    (BI.wand_intro (Complete.trans BI.sep_sep_sep_comm.mp (BI.sep_mono
      (BI.wand_elim BI.and_elim_l) (BI.wand_elim BI.and_elim_l))))

instance storeAnd {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable (P ∧ₙ Q) H :=
  combine Connectives.and Formula.conj (fun _ _ => rfl)
    (BI.wand_intro (BI.and_intro
      (Complete.trans (BI.sep_mono BI.sep_elim_left BI.and_elim_l) (BI.wand_elim BI.and_elim_l))
      (Complete.trans (BI.sep_mono BI.sep_elim_right BI.and_elim_r) (BI.wand_elim BI.and_elim_l))))

instance storeOr {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable (P ∨ₙ Q) H :=
  combine Connectives.or Formula.disj (fun _ _ => rfl)
    (BI.wand_intro (Complete.trans BI.sep_or_left.mp (BI.or_elim
      (BI.or_intro_left_trans (BI.wand_elim (Complete.trans BI.sep_elim_left BI.and_elim_l)))
      (BI.or_intro_right_trans (BI.wand_elim (Complete.trans BI.sep_elim_right BI.and_elim_l))))))

instance storeWand {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable (P -∗ₙ Q) H := by
  apply combine Connectives.wand Formula.wand (fun _ _ => rfl)
  intro U V X Y
  apply BI.wand_intro
  apply BI.wand_intro
  refine Complete.trans (Complete.trans BI.sep_assoc_l (BI.sep_mono_right BI.sep_symm)) ?_
  refine Complete.trans BI.sep_sep_sep_comm.mp ?_
  refine Complete.trans (BI.sep_mono_left (BI.wand_elim BI.and_elim_r)) ?_
  rw [BI.sep_left_comm.to_eq, (BI.sep_comm (P := U) (Q := U -∗ₙ V)).to_eq]
  exact Complete.trans (BI.sep_mono_right BI.wand_elim_left) (BI.wand_elim BI.and_elim_l)

instance fromSep {P Q H K : iProp s} [Storable P H] [Storable Q K] :
    Storable (P ∗ₙ Q) (H ∗ₙ K) :=
  @storeSep s P Q _ (weaken (H := H) BI.sep_elim_left)
    (weaken (H := K) BI.sep_elim_right)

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
    (BI.wand_intro (BI.forall_intro fun n => Complete.trans
      (BI.sep_mono_right (BI.forall_elim n)) (BI.wand_elim (BI.forall_elim n))))

instance storeEx {P : Nat → iProp s} {H : iProp s} [∀ n, Storable (P n) H] :
    Storable (someOf P) H :=
  quantify someOf Formula.ex (fun _ => rfl)
    (BI.wand_intro (Complete.trans BI.sep_exists_left.mp (BI.exists_elim fun n =>
      Complete.trans (BI.wand_elim (BI.forall_elim n)) (BI.exists_intro n))))

/-- A simultaneous family of initial facts can supply each conversion.
An existential support would give evidence for just one index. -/
instance fromAll {P H : Nat → iProp s} [∀ n, Storable (P n) (H n)] :
    Storable (all P) (all H) :=
  @storeAll s P _ fun n => weaken (H := H n) (BI.forall_elim n)

instance fromAllEx {P H : Nat → iProp s} [∀ n, Storable (P n) (H n)] :
    Storable (someOf P) (all H) :=
  @storeEx s P _ fun n => weaken (H := H n) (BI.forall_elim n)

/-- The initializer pays for P exactly once. Persistence lets us retain
the conversion that was chosen in its presence. -/
theorem pack {P H : iProp s} [p : Storable P H] (init : H ⊢ₙ P) :
    H ⊢ₙ someOf fun c => codec P c ∗ₙ denote c := by
  refine Complete.trans (BI.and_intro p.choose init) ?_
  refine Complete.trans BI.and_exists_right.mp (BI.exists_elim fun c => BI.exists_intro_trans c ?_)
  refine Complete.trans (BI.and_mono_left BI.persistently_of_intuitionistically) ?_
  refine Complete.trans BI.persistently_and_intuitionistically_sep_left.mp ?_
  refine Complete.trans (BI.sep_mono_left BI.intuitionistically_sep_idem.mpr) ?_
  rw [BI.sep_assoc.to_eq]
  exact BI.sep_mono_right (BI.wand_elim (Complete.trans BI.intuitionistically_elim BI.and_elim_l))

end Noel.Vault
