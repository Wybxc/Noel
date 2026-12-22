import Examples.Once.Slot
import Examples.Shared.Machine
import Noel.Vault.Named

/-! One physical word, one bank of exclusive payloads and one bank
of persistent names for descriptors. Only the linker sees the layout. -/
namespace Noel.Once.Store
open Cell Shared Ghost Vault.Named Iris.BI Iris.Std Carol
open scoped Carol.Local Noel.Logic

inductive Job
inductive Key

abbrev Base := Bank Memory
abbrev D := Vault.Desc Base (signature Key)

scoped instance layout : Model where
  carrier := Bank Memory ⊗ᵍ Base ⊗ᵍ Bank (Agreement D)
  word := ⟨SubG.left _ _⟩

scoped instance : InG User Job Memory :=
  ⟨(SubG.left _ _).thenInto (SubG.right _ _)⟩
scoped instance : InG User Key (Agreement D) :=
  ⟨(SubG.right _ _).thenInto (SubG.right _ _)⟩
scoped instance : Vault.InSig (signature Key) (signature Key) := ⟨.here⟩

def backend : Vault.Backend Base (signature Key) User :=
  ⟨(SubG.left _ _).thenInto (SubG.right _ _),emit Key D User⟩

def ns : Namespace := nroot.@(72 : Nat)

def row (k : Name Key) (f : Nat) (d : D) : Vault.Formula User :=
  .disj (.sep (ptCode (f+1)) (backend.compile (.sep (note k d) d))) (ptCode 0)

abbrev shared (k : Name Key) (f : Nat) : PropS :=
  ∃ d : D, V.token ns (row k f d)

theorem readNote (k : Name Key) (d : D) :
    backend.meaning (note k d) = announce (U := User) k d :=
  Vault.readInject backend (signature Key) k (fun _ => d)

theorem readRow (k : Name Key) (f : Nat) (d : D) :
    V.denote (row k f d) =
      ((pt (f+1) ∗ announce k d ∗ backend.meaning d) ∨ pt 0) := by
  change (((pt (f+1) ∗ backend.meaning (note k d) ∗ backend.meaning d) ∨ pt 0) : PropS) = _
  rw [readNote]

/-- Allocation publishes a name as well as the slot handle. The data
itself is moved into the full branch of the shared invariant. -/
theorem install (k : Name Key) (f : Nat) (d : D) :
    pt (f+1) ∗ announce k d ∗ backend.meaning d ⊢ |={⊤}=> □ shared k f ∗
      □ names backend k (backend.meaning d) := by
  have put : pt (f+1) ∗ announce k d ∗ backend.meaning d ⊢
      |={⊤}=> □ V.token ns (row k f d) := by
    refine Complete.trans ?_ (S.install (Vault.store_valid User) ⊤ ns (row k f d))
    rw [readRow]
    exact Noel.BI.or_intro_l
  iintro ⟨Hw,Hk,Hd⟩
  icases reusable (U := User) k d $$ Hk with #Hk
  imod put $$ [Hw Hd] with #Hi
  · iframe ∗ #
  imodintro
  isplit
  · imodintro
    iexists d
    iframe #
  imodintro
  iexists d
  iframe #
  ipureintro
  rfl

variable [p : Program]

/-- The CAS removes the description and payload together. Both branches
close the row as empty before any non-atomic computation. -/
theorem takeStep (k : Name Key) (f : Nat) (d : D) (E : CoPset) :
    V.denote (row k f d) ∗ emp ⊢ WP (Expr.cas (f+1) 0) @ E
      { seen => V.denote (row k f d) ∗ claimed (names backend k) f seen } := by
  rw [readRow]
  iintro ⟨H,_⟩
  icases H with (⟨Hw,Hk,Hd⟩ | Hw)
  · wp_apply (cas (f+1) (f+1) 0) using [Hw] as seen ⟨%eq,Hw⟩
    subst seen
    isimp only [ite_true] at Hw
    isimp only [claimed,ite_true]
    isplitl [Hw]
    · iright
      iexact Hw
    iexists (backend.meaning d)
    iframe
    iexists d
    iframe
    ipureintro
    rfl
  · wp_apply (cas 0 (f+1) 0) using [Hw] as seen ⟨%eq,Hw⟩
    subst seen
    isimp only [Nat.zero_ne_add_one,ite_false] at Hw
    isimp only [claimed,Nat.zero_ne_add_one,ite_false]
    isplitr []
    · iright
      iexact Hw
    iempintro

theorem take (k : Name Key) (f : Nat) :
    shared k f ⊢ WP (Expr.cas (f+1) 0) { seen => claimed (names backend k) f seen } := by
  iintro ⟨%d,H⟩
  iapply (openAtomic ns (row k f d) (casAtomic (f+1) 0) emp (claimed (names backend k) f)
    (takeStep k f d _))
  iframe
  all_goals iempintro

abbrev slot (ρ : Code) : Slot (world ρ) :=
  letI : Program := ⟨ρ⟩
  ⟨Name Key,shared,names backend,agree backend,take⟩

end Noel.Once.Store
