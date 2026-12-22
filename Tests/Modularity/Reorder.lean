import Examples.Directory.Catalog
import Examples.Directory.Transition

/-! Recompile a description after changing both signature and resource
layout. No descriptor or allocated name is cast between the two models. -/
namespace Noel.Registry.Reorder
open Ghost
open Vault (Signature Desc Emitter Backend InSig inject combine readInject)
open Iris.Std Connectives
open scoped Noel.Logic

/-- One library definition. Neither the order nor any extra symbol appears here. -/
def collection {B : Type} {s : Signature} [InSig Catalog.one s] [InSig Catalog.many s]
    (g : Name Catalog.FamilyKey) (k : Name Catalog.Entry) (ds : Nat → Desc B s) :=
  Catalog.book g fun i => Vault.Named.note k (ds i)

open scoped Catalog in
example (g : Name Catalog.FamilyKey) (k : Name Catalog.Entry) (ds : Nat → Catalog.D) :
    Catalog.backend.meaning (collection g k ds) =
      Catalog.row g (fun i => Vault.Named.note k (ds i)) := rfl

abbrev language := (Catalog.many.sum Transition.syntaxOf).sum Catalog.one
scoped instance : InSig Catalog.one language := ⟨.right .here⟩
scoped instance : InSig Catalog.many language := ⟨.left (.left .here)⟩
scoped instance : InSig Transition.syntaxOf language := ⟨.left (.right .here)⟩

abbrev D := Desc Base language
abbrev U := (Bank (Agreement (Nat → D)) ⊗ᵍ Bank (Agreement (D × D))) ⊗ᵍ
  (Bank (Agreement D) ⊗ᵍ Base)

scoped instance : InG U Catalog.FamilyKey (Agreement (Nat → D)) :=
  ⟨(SubG.left _ _).thenInto (SubG.left _ _)⟩
scoped instance : InG U Transition.Key (Agreement (D × D)) :=
  ⟨(SubG.right _ _).thenInto (SubG.left _ _)⟩
scoped instance : InG U Catalog.Entry (Agreement D) :=
  ⟨(SubG.left _ _).thenInto (SubG.right _ _)⟩

def backend : Backend Base language U :=
  ⟨(SubG.right _ _).thenInto (SubG.right _ _),
    combine (combine (Catalog.familyEmitter D U) (Transition.emit D U))
      (Vault.Named.emit Catalog.Entry D U)⟩

theorem readNote (k : Name Catalog.Entry) (d : D) :
    backend.meaning (Vault.Named.note k d) = announce (U := U) k d :=
  readInject backend Catalog.one k (fun _ => d)

theorem readCollection (g : Name Catalog.FamilyKey) (k : Name Catalog.Entry) (ds : Nat → D) :
    backend.meaning (collection g k ds) =
      announce (U := U) g (fun i => Vault.Named.note k (ds i)) :=
  readInject backend Catalog.many g (fun i => Vault.Named.note k (ds i))

theorem readEdge (k : Name Transition.Key) (p q : D) :
    backend.meaning (Transition.edge k p q) = announce (U := U) k (p,q) :=
  readInject backend Transition.syntaxOf k (fun (b : Bool) => if b then q else p)

/-- A single new row can mention both old operations. -/
theorem install (E : CoPset) (N : Namespace) (k : Name Transition.Key)
    (g : Name Catalog.FamilyKey) (h : Name Catalog.Entry) (ds : Nat → D) :
    let p := Vault.Named.note h (ds 0)
    let q := collection g h ds
    announce (U := U) k (p,q) ⊢ₙ (Vault.store U).shift E E
      (box ((Vault.vault U).token N (backend.compile (Transition.edge k p q)))) :=
  (Vault.store U).install (Vault.store_valid U) E N
    (backend.compile (Transition.edge k (Vault.Named.note h (ds 0)) (collection g h ds)))

end Noel.Registry.Reorder
