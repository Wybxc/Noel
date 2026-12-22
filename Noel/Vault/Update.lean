import Noel.Vault.Resource
import Noel.Core.Mask

/-! Each store defines the masked update for one world. -/
namespace Noel.Vault
open Iris.Std Connectives
open scoped Noel.Logic
section
variable {U A : Type} [BI A] [Persistence A] (V : Vault U A)

/-- The finite table is owned once. At each name the world contains either
the enabled token or the disabled token with its decoded body. -/
def wsat (en : CoPset → A) (dis : Pos → A) : A :=
  (someOf fun t : List (Pos × Formula U) => Connectives.pure (t.map Prod.fst).Nodup ∗ₙ V.authority t ∗ₙ
    t.foldr (fun row acc =>
      ((en {row.1} ∨ₙ dis row.1 ∗ₙ V.denote row.2) ∗ₙ acc)) emp)

end

variable {R U : Type} [RA R]
namespace Store
variable (S : Store U R)

def pool (E : CoPset) : Assertion R :=
  (S.vault.wsat S.masks.en S.dis ∗ₙ S.masks.en E)

def shift (E F : CoPset) (P : Assertion R) : Assertion R :=
  (S.pool E -∗ₙ BasicUpdate.upd (S.pool F ∗ₙ P))

@[instance_reducible] def updates : MaskedUpdate (Assertion R) where
  shift := S.shift
  subset := by sorry -- GAP U1
  mono := by sorry -- GAP U2
  trans := by sorry -- GAP U3
  mask_frame_right_strong := by sorry -- GAP U4
  frame_right := by sorry -- GAP U5

/-- Exchange one closed row for its token and the linear close wand. -/
theorem access (ok : S.Valid) {E : CoPset} {N : Namespace} (h : nclose N ⊆ E)
    (P : Assertion R) [S.vault.Rep P] :
    S.vault.inv N P ⊢ₙ S.shift E (E \ nclose N)
      (P ∗ₙ (P -∗ₙ S.shift (E \ nclose N) E emp)) := by
  sorry -- GAP I1

/-- Allocate with the body in hand and return a persistent handle. -/
theorem alloc (ok : S.Valid) (E : CoPset) (N : Namespace)
    (P : Assertion R) [S.vault.Rep P] :
    P ⊢ₙ S.shift E E (S.vault.inv N P) := by
  sorry -- GAP I2

end Store

variable [RA U]

/-- Split the explicit initial element into the empty table, the full mask
and the initial user component. -/
theorem start_pool {u : U} (hu : RA.valid u) :
    (((store U).pool ⊤ ∗ₙ (vault U).own u)).holds
      ⟨start u, start_valid hu⟩ := by
  sorry -- GAP C11

end Noel.Vault
