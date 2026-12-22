import Noel.Vault.Signature
import Examples.Directory.Roles
import Noel.Vault.Update

/-! Two independent publishers, one for a descriptor and one for a
Nat-indexed family. The latter can publish ownership of the former.
Neither one extends the fields of the Vault resource. -/
namespace Noel.Registry
open Ghost
open Vault (Signature Desc Emitter Backend InSig inject combine readInject)
open RA Connectives Iris.Std
open scoped Noel.Logic

namespace Catalog
inductive Entry
inductive FamilyKey

def one : Signature := ⟨Name Entry,fun _ => Unit⟩
def many : Signature := ⟨Name FamilyKey,fun _ => Nat⟩

def singleEmitter (D U : Type) [RA U] [InG U Entry (Agreement D)] :
    Emitter one D U :=
  fun γ ds => InG.route (Role := Entry) |>.put
    (Bank.single (Name.index (Role := Entry) γ) (Agreement.single (ds ())))

def familyEmitter (D U : Type) [RA U] [InG U FamilyKey (Agreement (Nat → D))] :
    Emitter many D U :=
  fun γ ds => InG.route (Role := FamilyKey) |>.put
    (Bank.single (Name.index (Role := FamilyKey) γ) (Agreement.single (D := Nat → D) ds))

def note {B : Type} {s : Signature} [InSig one s]
    (γ : Name Entry) (d : Desc B s) : Desc B s := inject one γ (fun _ => d)
def book {B : Type} {s : Signature} [InSig many s]
    (γ : Name FamilyKey) (ds : Nat → Desc B s) : Desc B s := inject many γ ds

/- Only the linker knows the product layout. -/
abbrev language := one.sum many
scoped instance : InSig one language := ⟨.left .here⟩
scoped instance : InSig many language := ⟨.right .here⟩

abbrev D := Desc Base language
abbrev Books := Bank (Agreement D) ⊗ᵍ Bank (Agreement (Nat → D))
abbrev U := Base ⊗ᵍ Books
abbrev A := Assertion (Vault.Res U)
abbrev V := Vault.vault U

scoped instance : InG U TicketRole Cell.Memory :=
  ⟨(SubG.left _ _).thenInto (SubG.left _ _)⟩
scoped instance : InG U CountRole Cell.Memory :=
  ⟨(SubG.right _ _).thenInto (SubG.left _ _)⟩
scoped instance : InG U Entry (Agreement D) :=
  ⟨(SubG.left _ _).thenInto (SubG.right _ _)⟩
scoped instance : InG U FamilyKey (Agreement (Nat → D)) :=
  ⟨(SubG.right _ _).thenInto (SubG.right _ _)⟩

def backend : Backend Base language U :=
  ⟨SubG.left _ _,combine (singleEmitter D U) (familyEmitter D U)⟩

abbrev receipt (γ : Name Entry) (d : D) : A := announce γ d
abbrev row (γ : Name FamilyKey) (ds : Nat → D) : A := announce γ ds

def ticket (γ : Name TicketRole) : D :=
  .base ((SubG.left _ _).put (Bank.single γ.index (view 1)))

theorem readTicket (γ : Name TicketRole) :
    backend.meaning (ticket γ) = own (U := U) γ (view 1) := rfl
theorem readNote (γ : Name Entry) (d : D) :
    backend.meaning (note γ d) = receipt γ d := rfl
theorem readBook (γ : Name FamilyKey) (ds : Nat → D) :
    backend.meaning (book γ ds) = row γ ds := rfl

/-- The outer invariant stores a family whose members include another
extension's atom. The existing concrete allocator suffices. -/
theorem install (E : CoPset) (N : Namespace) (g : Name FamilyKey)
    (h : Name Entry) (payload : Nat → D) :
    let ds := fun i => note h (payload i)
    row g ds ⊢ₙ (Vault.store U).shift E E
      (box (V.token N (backend.compile (book g ds)))) :=
  (Vault.store U).install (Vault.store_valid U) E N
    (backend.compile (book g (fun i => note h (payload i))))

example (n : Namespace) (g : Name FamilyKey) (h : Name Entry) (ds : Nat → D) :
    V.Rep (V.inv n (row g (fun i => note h (ds i)))) := inferInstance

theorem differentSyntax :
    let p : D := .pure True
    p ≠ Desc.conj p p ∧ backend.meaning p = backend.meaning (.conj p p) := by
  intro p
  constructor
  · intro h; cases h
  exact Complete.antisymm (BI.and_intro Complete.refl Complete.refl) BI.and_elim_l

end Catalog
end Noel.Registry
