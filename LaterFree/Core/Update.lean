import LaterFree.Core.Adapter
import LaterFree.Core.Storage

/-! Build one local masked-update instance for a fixed world. There is
intentionally no global choice of invariant table or of enabled tokens. -/
namespace LaterFree
open Iris Iris.Std Iris.BI
variable {R U : Type} [RA R]

structure Enabled (R : Type) [RA R] where
  en : CoPset → Assertion R
  zero : en ∅ ⊣⊢ emp
  combine : ∀ E F, en E ∗ en F ⊣⊢ ⌜E ## F⌝ ∗ en (E ∪ F)

structure Store (U R : Type) [RA R] where
  vault : Vault U (Assertion R)
  masks : Enabled R
  dis : Pos → Assertion R

namespace Store
variable (S : Store U R)

def pool (E : CoPset) : Assertion R :=
  iprop(S.vault.wsat S.masks.en S.dis ∗ S.masks.en E)

def shift (E F : CoPset) (P : Assertion R) : Assertion R :=
  iprop(S.pool E -∗ |==> S.pool F ∗ P)

@[instance_reducible] def updates : BIFUpdate (Assertion R) where
  fupd := S.shift
  ne := ⟨fun {_ _ _} h => congrArg (S.shift _ _) h⟩
  subset := by sorry -- GAP U1
  except0 := by
    intro E F P r h
    exact Or.elim h False.elim id
  mono := by sorry -- GAP U2
  trans := by sorry -- GAP U3
  mask_frame_right_strong := by sorry -- GAP U4
  frame_right := by sorry -- GAP U5

/-- Laws required of the concrete storage algebra. These are obligations
for a provider, never implicit assumptions on arbitrary tokens. -/
structure Valid : Prop where
  handle_copy : ∀ i c, S.vault.handle i c ⊢ □ S.vault.handle i c
  saved_copy : ∀ n c, S.vault.saved n c ⊢ □ S.vault.saved n c
  saved_agree : ∀ n c d, S.vault.saved n c ∗ S.vault.saved n d ⊢ ⌜c = d⌝
  saved_alloc : ∀ c, emp ⊢ |==> ∃ n, S.vault.saved n c
  lookup : ∀ t i c, S.vault.authority t ∗ S.vault.handle i c ⊢ ⌜(i,c) ∈ t⌝
  disable_once : ∀ i, S.dis i ∗ S.dis i ⊢ False
  extend : ∀ t N c, S.vault.authority t ⊢ |==>
    ∃ i, ⌜i ∈ nclose N ∧ i ∉ t.map Prod.fst⌝ ∗
      S.vault.authority ((i,c) :: t) ∗ S.vault.handle i c ∗ S.dis i

/-- Exchange one closed row for its token and the linear close wand. -/
theorem access (ok : S.Valid) {E : CoPset} {N : Namespace} (h : nclose N ⊆ E)
    (P : Assertion R) [S.vault.Rep P] :
    S.vault.inv N P ⊢ S.shift E (E \ nclose N)
      iprop(P ∗ (P -∗ S.shift (E \ nclose N) E BIBase.emp)) := by
  sorry -- GAP I1

/-- Allocate with the body in hand and return a persistent handle. -/
theorem alloc (ok : S.Valid) (E : CoPset) (N : Namespace)
    (P : Assertion R) [S.vault.Rep P] :
    P ⊢ S.shift E E (S.vault.inv N P) := by
  sorry -- GAP I2

end Store
end LaterFree
