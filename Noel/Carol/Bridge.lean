import Noel.Core.Mask
import Noel.Vault.Storage
import Iris.ProofMode

/-! Open Noel.Carol to use the upstream proof mode on native assertions.
The additional laws below are consequences of discreteness. No modal
induction or contractiveness instance is exported. -/
namespace Noel.Carol
open Iris.Std

variable {A : Type} [Noel.BI A] [Persistence A]

section Construction
local instance metric (T : Type) : Iris.COFE T := Iris.COFE.ofDiscrete T

private theorem discrete₂ {T : Type} (f : T → T → T) :
    Iris.OFE.NonExpansive₂ f :=
  ⟨by
    intro n x y h a b k
    change x = y at h
    change a = b at k
    change f x a = f y b
    rw [h,k]⟩

@[reducible] def operations (A : Type) [Noel.BI A] [Persistence A] :
    Iris.BI.BIBase A where
  Entails := OrderOps.entails
  emp := Connectives.emp
  pure := Connectives.pure
  and := Connectives.and
  or := Connectives.or
  imp := Connectives.imp
  sForall := OrderOps.meet
  sExists := OrderOps.join
  sep := Connectives.sep
  wand := Connectives.wand
  persistently := Persistence.keep
  later := id

attribute [local instance] operations

scoped instance bridge : Iris.BI A where
  toCOFE := Iris.COFE.ofDiscrete A
  toBIBase := operations A
  entails_refl := Complete.refl
  entails_trans := Complete.trans
  equiv_iff := ⟨by rintro rfl; exact ⟨Complete.refl, Complete.refl⟩,
    fun h => Complete.antisymm h.mp h.mpr⟩
  and_ne := discrete₂ _
  or_ne := discrete₂ _
  imp_ne := discrete₂ _
  sForall_ne h := congrArg OrderOps.meet (Iris.liftRel_eq.mp h)
  sExists_ne h := congrArg OrderOps.join (Iris.liftRel_eq.mp h)
  sep_ne := discrete₂ _
  wand_ne := discrete₂ _
  persistently_ne := ⟨fun {_ _ _} h => congrArg Persistence.keep h⟩
  later_ne := ⟨fun {_ _ _} h => h⟩
  pure_intro := BI.pure_intro
  pure_elim' := BI.pure_elim'
  and_elim_l := BI.and_elim_l
  and_elim_r := BI.and_elim_r
  and_intro := BI.and_intro
  or_intro_l := BI.or_intro_l
  or_intro_r := BI.or_intro_r
  or_elim := BI.or_elim
  imp_intro := BI.imp_intro
  imp_elim := BI.imp_elim
  sForall_intro := BI.sForall_intro
  sForall_elim := BI.sForall_elim
  sExists_intro := BI.sExists_intro
  sExists_elim := BI.sExists_elim
  sep_mono := BI.sep_mono
  emp_sep := ⟨BI.emp_sep.mp, BI.emp_sep.mpr⟩
  sep_symm := BI.sep_symm
  sep_assoc_l := BI.sep_assoc_l
  wand_intro := BI.wand_intro
  wand_elim := BI.wand_elim
  persistently_mono := Persistence.mono
  persistently_idem_2 := Persistence.idem
  persistently_emp_2 := Persistence.unit
  persistently_and_2 := Persistence.conj
  persistently_absorb_l := Persistence.absorb
  persistently_and_l := Persistence.split
  later_mono := fun h => h
  later_intro := Complete.refl
  later_sForall_2 := by
    intro Φ
    apply BI.sForall_intro
    intro p hp
    exact Complete.trans (BI.and_intro (BI.sForall_elim ⟨p,rfl⟩) (BI.pure_intro hp))
      (BI.imp_elim Complete.refl)
  later_sExists_false := by
    intro Φ
    apply BI.sExists_elim
    intro p hp
    exact Complete.trans (BI.and_intro (BI.pure_intro hp) Complete.refl)
      (Complete.trans (BI.sExists_intro ⟨p,rfl⟩) BI.or_intro_r)
  later_sep := ⟨Complete.refl, Complete.refl⟩
  later_persistently := ⟨Complete.refl, Complete.refl⟩
  later_false_em := Complete.trans (BI.imp_intro BI.and_elim_l) BI.or_intro_r

end Construction

scoped instance affine [Noel.Affine A] : Iris.BI.BIAffine A :=
  ⟨fun _ => ⟨Noel.Affine.drop⟩⟩

scoped instance basic [BasicUpdate A] : Iris.BIUpdate A where
  bupd := BasicUpdate.upd
  bupd_ne := ⟨fun {_ _ _} h => congrArg BasicUpdate.upd h⟩
  intro := BasicUpdate.intro
  mono := BasicUpdate.mono
  trans := BasicUpdate.trans
  frame_right := BasicUpdate.frame_right

scoped instance masked [MaskedUpdate A] : Iris.BIFUpdate A where
  fupd := MaskedUpdate.shift
  ne := ⟨fun {_ _ _} h => congrArg (MaskedUpdate.shift _ _) h⟩
  subset := MaskedUpdate.subset
  except0 := BI.or_elim (BI.pure_elim' False.elim) Complete.refl
  mono := MaskedUpdate.mono
  trans := MaskedUpdate.trans
  mask_frame_right_strong := MaskedUpdate.mask_frame_right_strong
  frame_right := MaskedUpdate.frame_right

/- Instance lookup indexes the head symbol, even for definitionally equal
operations. These views let IPM consume native rules without re-stating them. -/
open Iris.ProofMode
scoped instance entailment (P Q : A) d io ioP :
    AsEmpValid0 d (OrderOps.entails P Q) io A bridge ioP iprop(P -∗ Q) :=
  asEmpValid_entails d io ioP P Q

/-- Preserve the separating head for IPM's frame search on rule premises. -/
scoped instance (priority := default + 10) spatialPremise (P Q T : A) d io ioP :
    AsEmpValid0 d (OrderOps.entails (Connectives.sep P Q) T) io A bridge ioP iprop(P ∗ Q -∗ T) :=
  asEmpValid_entails d io ioP iprop(P ∗ Q) T

open Iris.Std in
scoped instance (priority := default + 10) updatePremise [MaskedUpdate A]
    (E F : CoPset) (P T : A) d io ioP :
    AsEmpValid0 d (OrderOps.entails (MaskedUpdate.shift E F P) T) io A bridge ioP
      iprop((|={E,F}=> P) -∗ T) :=
  asEmpValid_entails d io ioP iprop(|={E,F}=> P) T

scoped instance sepView (P Q : A) : FromSep (Connectives.sep P Q) P Q :=
  ⟨Complete.refl⟩

/-- Run the same frame search on a native separation as on a client goal. -/
scoped instance frameSep (p : Bool) (R P Q T : A)
    [h : Iris.ProofMode.Frame p R iprop(P ∗ Q) T] :
    Iris.ProofMode.Frame p R (Connectives.sep P Q) T := h

scoped instance (priority := default + 20) takeBox (p : Bool) (P Q : A)
    [IntoPersistently true P Q] : IntoPersistently p (box P) Q :=
  intoPersistently_intuitionistically p P Q

scoped instance takeSep (P Q : A) : IntoSep (Connectives.sep P Q) P Q :=
  ⟨Complete.refl⟩

scoped instance takePure (p : Prop) : IntoPure (Connectives.pure p : A) p :=
  ⟨Complete.refl⟩

scoped instance sepFact [Noel.Affine A] (p : Prop) (Q : A) :
    IntoExists (Connectives.sep (Connectives.pure p) Q) (fun _ : p => Q) :=
  inferInstanceAs (IntoExists iprop(⌜p⌝ ∗ Q) (fun _ : p => Q))

scoped instance wandView (P Q : A) io : FromWand (Connectives.wand P Q) io P Q :=
  ⟨Complete.refl⟩

scoped instance givePure (p : Prop) io : FromPure false (Connectives.pure p : A) io p :=
  ⟨Complete.refl⟩

scoped instance takeExists {ι : Sort _} (P : ι → A) : IntoExists (someOf P) P :=
  ⟨Complete.refl⟩

scoped instance giveExists {ι : Sort _} (P : ι → A) : FromExists (someOf P) P :=
  ⟨Complete.refl⟩

scoped instance allView {ι : Sort _} (P : ι → A) : FromForall (all P) P :=
  ⟨Complete.refl⟩

variable {U : Type} (V : Vault U A)

scoped instance storedPure (p : Prop) : V.Rep iprop(⌜p⌝) := V.repPure p
scoped instance storedAnd {P Q : A} [V.Rep P] [V.Rep Q] :
    V.Rep iprop(P ∧ Q) := V.repAnd (P := P) (Q := Q)
scoped instance storedOr {P Q : A} [V.Rep P] [V.Rep Q] :
    V.Rep iprop(P ∨ Q) := V.repOr (P := P) (Q := Q)
scoped instance storedSep {P Q : A} [V.Rep P] [V.Rep Q] :
    V.Rep iprop(P ∗ Q) := V.repSep (P := P) (Q := Q)
scoped instance storedWand {P Q : A} [V.Rep P] [V.Rep Q] :
    V.Rep iprop(P -∗ Q) := V.repWand (P := P) (Q := Q)
scoped instance storedBox {P : A} [V.Rep P] :
    V.Rep iprop(□ P) := V.repPersist (P := P)
scoped instance storedAll {P : Nat → A} [∀ n, V.Rep (P n)] :
    V.Rep iprop(∀ n, P n) := V.repAll (P := P)
scoped instance storedExists {P : Nat → A} [∀ n, V.Rep (P n)] :
    V.Rep iprop(∃ n, P n) := V.repEx (P := P)

scoped instance unpackCode (P : A) (F : Vault.Formula U → A) :
    IntoExists (V.withCode P F) (fun c => iprop(V.codec P c ∗ F c)) :=
  ⟨Complete.refl⟩

scoped instance packCode (P : A) (F : Vault.Formula U → A) :
    FromExists (V.withCode P F) (fun c => iprop(V.codec P c ∗ F c)) :=
  ⟨Complete.refl⟩

scoped instance keepCodec (P : A) (c : Vault.Formula U) :
    Iris.BI.Persistent (V.codec P c) :=
  inferInstanceAs (Iris.BI.Persistent iprop(□ ((P -∗ V.denote c) ∧ (V.denote c -∗ P))))

/-- Carol syntax also participates in allocation-time packing. -/
scoped instance storeBox [Noel.Affine A] (P : A) :
    V.Storable iprop(□ P) := V.storableBox P

scoped instance storeSep [Noel.Affine A] {P Q : A} [V.Storable P] [V.Storable Q] :
    V.Storable iprop(P ∗ Q) := V.storableSep (P := P) (Q := Q)

end Noel.Carol
