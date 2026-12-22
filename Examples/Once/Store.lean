import Examples.Once.Slot
import Examples.Shared.Machine

/-! One word, an exclusive job and an agreement name for its assertion. -/
namespace Noel.Once.Store
open Cell Shared Ghost Iris.BI Iris.Std Carol
open scoped Carol.Local

inductive Job
inductive Key

scoped instance layout : Model where
  layout := bank Word Memory ⊕ᵍ bank Job Memory ⊕ᵍ bank Key (Saved Unit)

def ns : Namespace := nroot.@(72 : Nat)

abbrev full (k : Name Key) (f : Nat) (P : PropS) : PropS :=
  pt (f+1) ∗ saved k P ∗ P

abbrev row (k : Name Key) (f : Nat) (P : PropS) : PropS :=
  full k f P ∨ pt 0

abbrev shared (k : Name Key) (f : Nat) : PropS :=
  ∃ P, inv ns (row k f P)

/-- A received name already certifies storage. Only the payload itself
moves into the invariant. -/
theorem install (k : Name Key) (f : Nat) (P : PropS) :
    pt (f+1) ∗ saved k P ∗ P ⊢ |={⊤}=> □ shared k f ∗ □ saved k P := by
  iintro ⟨Hw,#Hk,HP⟩
  ihave %ok := saved_storable k P $$ Hk
  letI : Storable P := ok
  have put := inv_alloc_from ⊤ ns (row k f P) (H := full k f P) Noel.BI.or_intro_l
  imod put $$ [Hw HP] with #Hi
  · iunfold full
    iframe ∗ #
  imodintro
  isplit
  · imodintro
    iexists P
    iframe #
  imodintro
  iframe #

variable [p : Program]

/-- Both branches close the invariant as empty before any callback. -/
theorem takeStep (k : Name Key) (f : Nat) (P : PropS) (E : CoPset) :
    row k f P ∗ emp ⊢ WP (Expr.cas (f+1) 0) @ E
      { seen => row k f P ∗ claimed (saved k) f seen } := by
  iintro ⟨H,_⟩
  icases H with (⟨Hw,Hk,Hd⟩ | Hw)
  · wp_apply (cas (f+1) (f+1) 0) using [Hw] as seen ⟨%eq,Hw⟩
    subst seen
    isimp only [ite_true] at Hw
    isimp only [claimed,ite_true]
    isplitl [Hw]
    · iright
      iexact Hw
    iexists P
    iframe
  · wp_apply (cas 0 (f+1) 0) using [Hw] as seen ⟨%eq,Hw⟩
    subst seen
    isimp only [Nat.zero_ne_add_one,ite_false] at Hw
    isimp only [claimed,Nat.zero_ne_add_one,ite_false]
    isplitr []
    · iright
      iexact Hw
    iempintro

theorem take (k : Name Key) (f : Nat) :
    shared k f ⊢ WP (Expr.cas (f+1) 0) { seen => claimed (saved k) f seen } := by
  iintro ⟨%P,H⟩
  iapply (wp_inv (world p.code) (N := ns) CoPset.subseteq_top
    (row k f P) (casAtomic (f+1) 0) emp (claimed (saved k) f) (takeStep k f P _))
  iframe
  all_goals iempintro

abbrev slot (ρ : Code) : Slot (world ρ) :=
  letI : Program := ⟨ρ⟩
  ⟨naming resources Key,shared,take⟩

end Noel.Once.Store
