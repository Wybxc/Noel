import Examples.HeapLang.Once.Slot
import Noel.Ghost.Agreement
import Noel.HeapLang

/-! The invariant owns an address. A successful CAS removes the payload
and its receipt before any user code is entered. -/
namespace Noel.HeapLang.Once.Store
open Ghost Jingle.BI Jingle.Std Carol
open scoped Carol.Local

inductive Key
def ns : Namespace := nroot.@(72 : Nat)

variable [m : Model] [InG resources Key (Saved Unit)]

abbrev full (k : Name Key) (a f : Val) (P : PropH) : PropH :=
  a ↦ f ∗ saved k P ∗ P

abbrev row (k : Name Key) (a f : Val) (P : PropH) : PropH :=
  full k a f P ∨ a ↦ Val.unit

abbrev shared (k : Name Key) (a f : Val) : PropH :=
  ⌜f ≠ .unit⌝ ∗ ∃ P, inv ns (row k a f P)

theorem install (k : Name Key) (a f : Val) (ne : f ≠ .unit) (P : PropH) :
    a ↦ f ∗ saved k P ∗ P ⊢ |={⊤}=> □ shared k a f ∗ □ saved k P := by
  iintro ⟨Hw,#Hk,HP⟩
  ihave %ok := saved_storable k P $$ Hk
  letI : Storable P := ok
  have put := inv_alloc_from ⊤ ns (row k a f P) (H := full k a f P) Noel.BI.or_intro_l
  imod put $$ [Hw HP] with #Hi
  · iunfold full
    iframe ∗ #
  imodintro
  isplit
  · imodintro
    isplitr []
    · ipureintro
      exact ne
    iexists P
    iframe #
  imodintro
  iframe #

variable [p : Program]

theorem take (k : Name Key) (a f : Val) :
    closed (world p.code) => shared k a f ⊢
      WP (Expr.cas a f .unit) { seen => claimed (saved k) f seen } := by
  wp_closed
  iintro ⟨%ne,%P,H⟩
  iinv H with (⟨Ha,Hk,HP⟩ | Ha)
  · wp_cas Ha
    isimp only [ite_true] at Ha
    isimp only [claimed, ite_true]
    isplitl [Ha]
    · iright
      iexact Ha
    iexists P
    iframe
  · wp_cas_fail Ha with ne.symm
    isimp only [claimed, ite_eq_right ne.symm]
    isplitr []
    · iright
      iexact Ha
    iempintro

abbrev slot (ρ : Code) : Slot (world ρ) :=
  letI : Program := ⟨ρ⟩
  ⟨naming resources Key, shared, take⟩

end Noel.HeapLang.Once.Store
