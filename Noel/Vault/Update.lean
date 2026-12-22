import Noel.Vault.Resource

/-! Each store defines the masked update for one world. -/
namespace Noel.Vault
open Iris Iris.BI Iris.Std
section
variable {U A : Type} [BI A] (V : Vault U A)

/-- The finite table is owned once. At each name the world contains either
the enabled token or the disabled token with its decoded body. -/
def wsat (en : CoPset → A) (dis : Pos → A) : A :=
  iprop(∃ t : List (Pos × Formula U), ⌜(t.map Prod.fst).Nodup⌝ ∗ V.authority t ∗
    t.foldr (fun row acc =>
      iprop((en {row.1} ∨ dis row.1 ∗ V.denote row.2) ∗ acc)) BIBase.emp)

end

variable {R U : Type} [RA R]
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

variable [RA U]

/-- Split the explicit initial element into the empty table, the full mask
and the initial user component. -/
theorem start_pool {u : U} (hu : RA.valid u) :
    (iprop((store U).pool ⊤ ∗ (vault U).own u)).holds
      ⟨start u, start_valid hu⟩ := by
  sorry -- GAP C11

end Noel.Vault
