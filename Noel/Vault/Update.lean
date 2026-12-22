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

/-- The concrete update is constructed in every fiber before closing it. -/
def indexed : Fiber.Update CoPset (Assertion R) := Fiber.Update.world S.pool

def shift (E F : CoPset) (P : Assertion R) : Assertion R := S.indexed.eval E F P

theorem shift_eq (E F : CoPset) (P : Assertion R) :
    S.shift E F P = (S.pool E -∗ₙ BasicUpdate.upd (S.pool F ∗ₙ P)) := rfl

private theorem pool_merge (E D : CoPset) :
    S.pool E ∗ₙ S.masks.en D ⊣⊢ₙ Connectives.pure (E ## D) ∗ₙ S.pool (E ∪ D) := by
  apply BI.equiv_iff.mp
  unfold pool
  rw [BI.assoc, BI.equiv_iff.mpr (S.masks.combine E D), ← BI.assoc,
    BI.comm (Q := Connectives.pure (E ## D)), BI.assoc]

private theorem pool_split {E D : CoPset} (h : E ## D) :
    (S.pool E ∗ₙ S.masks.en D) = S.pool (E ∪ D) := by
  rw [BI.equiv_iff.mpr (S.pool_merge E D)]
  have e : (Connectives.pure (E ## D) : Assertion R) = emp :=
    Complete.antisymm Affine.drop (BI.pure_intro h)
  rw [e, BI.unit]

/-- Reserve the difference once and pass it to the restoring wand. -/
theorem restrictMask {E F : CoPset} (h : F ⊆ E) :
    emp ⊢ₙ S.shift E F (S.shift F E emp) := by
  have split := S.pool_split (E := F) (D := E \ F) LawfulSet.disjoint_diff_right
  rw [LawfulSet.subset_union_diff h] at split
  rw [shift_eq, shift_eq]
  apply BI.wand_intro
  refine Complete.trans BI.emp_sep.mp (Complete.trans ?_ BasicUpdate.intro)
  rw [← split]
  apply BI.sep_right
  apply BI.wand_intro
  rw [BI.comm, split]
  exact Complete.trans BI.sep_emp.mpr BasicUpdate.intro

/-- The restored pool and the reserved piece themselves witness disjointness. -/
theorem extendMask {E F D : CoPset} {P : Assertion R} (h : E ## D) :
    S.shift E F (Connectives.pure (F ## D) →ₙ P) ⊢ₙ S.shift (E ∪ D) (F ∪ D) P := by
  rw [shift_eq, shift_eq]
  apply BI.wand_intro
  rw [← S.pool_split h, ← BI.assoc]
  refine Complete.trans (BI.sep_left (BI.wand_elim Complete.refl)) ?_
  refine Complete.trans BasicUpdate.frame_right (BasicUpdate.mono ?_)
  rw [BI.assoc, BI.comm (Q := S.masks.en D), ← BI.assoc,
    BI.equiv_iff.mpr (S.pool_merge F D), BI.assoc]
  refine BI.wand_elim (BI.pure_spec.mpr fun hd _ => BI.wand_intro ?_)
  refine Complete.trans (BI.sep_left Affine.drop) (Complete.trans BI.emp_sep.mp (BI.sep_right ?_))
  exact Complete.trans (BI.and_intro Complete.refl (BI.pure_intro hd)) (BI.imp_elim Complete.refl)

@[instance_reducible] def updates : MaskedUpdate (Assertion R) where
  shift := S.shift
  subset := S.restrictMask
  mono := S.indexed.eval_mono
  trans := S.indexed.eval_trans
  mask_frame_right_strong := S.extendMask
  frame_right := S.indexed.eval_frame

/-- The closed class used by clients recovers the native indexed update. -/
theorem indexed_eq {Γ : Type} (E F : Γ → CoPset) (P : Fiber.Pred Γ (Assertion R)) :
    letI := S.updates
    (Fiber.masked (Assertion R)).run E F P = S.indexed.run E F P := by
  letI := S.updates
  exact funext fun x => (S.indexed.point E F P x).symm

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

theorem token_persistent (ok : S.Valid) (N : Namespace) (c : Formula U) :
    S.vault.token N c ⊢ₙ box (S.vault.token N c) := by
  unfold Vault.token
  apply BI.some_elim
  intro i
  apply BI.and_intro
  · exact Affine.drop
  · have hPure : (Connectives.pure (i ∈ nclose N) : Assertion R) ⊢ₙ
        Persistence.keep (Connectives.pure (i ∈ nclose N) : Assertion R) := by
      apply BI.pure_elim'
      intro hp
      exact Complete.trans (Affine.drop (P := Connectives.pure True))
        (Complete.trans Persistence.unit
          (Persistence.mono (BI.pure_intro (p := i ∈ nclose N) hp)))
    have hHandle : S.vault.handle i c ⊢ₙ
        Persistence.keep (S.vault.handle i c) :=
      Complete.trans (ok.handle_copy i c) BI.and_elim_r
    refine Complete.trans
      (Complete.trans (BI.sep_mono hPure hHandle)
        (BI.keep_sep (Connectives.pure (i ∈ nclose N) : Assertion R)
          (S.vault.handle i c))) ?_
    exact Persistence.mono
      (BI.some_intro (F := fun j =>
        (Connectives.pure (j ∈ nclose N) : Assertion R) ∗ₙ S.vault.handle j c) i)

theorem share (ok : S.Valid) (E : CoPset) (N : Namespace)
    (P : Assertion R) [r : S.vault.Rep P] :
    P ⊢ₙ S.shift E E (box (S.vault.inv N P)) :=
  Complete.trans (S.alloc ok E N P)
    (S.indexed.eval_mono (S.token_persistent ok N r.code))

/-- Install a body whose representation has already been chosen. -/
theorem install (ok : S.Valid) (E : CoPset) (N : Namespace) (c : Formula U) :
    S.vault.denote c ⊢ₙ S.shift E E (box (S.vault.token N c)) := by
  letI : S.vault.Rep (S.vault.denote c) := ⟨c,rfl⟩
  exact S.share ok E N (S.vault.denote c)

end Store

variable [RA U]

/-- Split the explicit initial element into the empty table, the full mask
and the initial user component. -/
theorem start_pool {u : U} (hu : RA.valid u) :
    (((store U).pool ⊤ ∗ₙ (vault U).own u)).holds
      ⟨start u, start_valid hu⟩ := by
  let unitG : Good (Res U) := ⟨empty, RA.unit_ok⟩
  have hauth : Valid (authorityRes (U := U) []) := by
    apply authority_valid_of_agrees
    constructor
    · refine ⟨[], ?_⟩
      rintro k ⟨x, hx⟩
      simp at hx
    · intro k x y hx
      simp at hx
  let authG : Good (Res U) := ⟨authorityRes (U := U) [], hauth⟩
  let maskG : Good (Res U) := ⟨maskRes U ⊤, mask_valid ⊤⟩
  let userRes : Res U := { empty with user := u }
  have huser : Valid userRes := by
    simp only [Valid, userRes, empty]
    refine ⟨hu, agrees_empty, agrees_empty, ?_, ?_, ?_, ?_⟩
    · intro i; simp
    · intro i; simp
    · refine ⟨[], ?_⟩
      intro i hi
      simp at hi
    · trivial
  let userG : Good (Res U) := ⟨userRes, huser⟩
  let F : List (Pos × Formula U) → Assertion (Res U) := fun t =>
    Connectives.pure (t.map Prod.fst).Nodup ∗ₙ
      ((vault U).authority t ∗ₙ
        t.foldr (fun row acc =>
          (((masks U).en {row.1} ∨ₙ
            ((store U).dis row.1 ∗ₙ (vault U).denote row.2)) ∗ₙ acc)) emp)
  have hmem : Assertion.own (authorityRes (U := U) []) ⊢ₙ F [] := by
    refine Complete.trans BI.emp_sep.mpr ?_
    refine BI.sep_mono ?_ ?_
    · exact BI.pure_intro List.nodup_nil
    · exact BI.sep_emp.mpr
  have hwsat_ent : Assertion.own (authorityRes (U := U) []) ⊢ₙ
      (vault U).wsat (masks U).en (store U).dis := by
    change Assertion.own (authorityRes (U := U) []) ⊢ₙ someOf F
    exact Complete.trans hmem (BI.some_intro (F := F) [])
  have hwsat : ((vault U).wsat (masks U).en (store U).dis).holds authG :=
    hwsat_ent authG (extends_refl (authorityRes (U := U) []))
  let poolRes : Res U := join (authorityRes (U := U) []) (maskRes U ⊤)
  have hpoolRes : Valid poolRes := by
    have htop : (⊤ : CoPset) = CoPset.full := rfl
    simp only [Valid, poolRes, join, maskRes, empty, Exclusive.merge]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [RA.unit_r]; exact RA.unit_ok
    · simpa using (agrees_empty (K := Pos) (X := Formula U))
    · simpa using (agrees_empty (K := Nat) (X := Nat → Formula U))
    · intro i
      have hb : CoPsetRaw.ElemOf i (⊤ : CoPset).tree = true := by
        rw [htop]
        have h : i ∈ CoPset.full := CoPset.mem_full
        change CoPsetRaw.ElemOf i CoPset.full.tree = true at h
        exact h
      simp [hb]
    · intro i; simp
    · refine ⟨[], ?_⟩
      intro i hi
      simp at hi
    · refine ⟨?_, ?_⟩
      · constructor
        · refine ⟨[], ?_⟩
          rintro k ⟨x, hx⟩
          simp at hx
        · intro k x y hx
          simp at hx
      · intro i c h
        rcases h with h | h <;> exact h.elim
  let poolG : Good (Res U) := ⟨poolRes, hpoolRes⟩
  have hpool : ((store U).pool ⊤).holds poolG := by
    change (((vault U).wsat (masks U).en (store U).dis) ∗ₙ (masks U).en ⊤).holds poolG
    refine ⟨authG, maskG, extends_refl poolRes, hwsat, ?_⟩
    exact extends_refl (maskRes U ⊤)
  have hown : ((vault U).own u).holds userG :=
    extends_refl userRes
  refine ⟨poolG, userG, ?_, hpool, hown⟩
  have hTop : (⊤ : CoPset) = CoPset.full := rfl
  have hjoin : RA.op poolRes userRes = start u := by
    change join poolRes userRes = start u
    apply Res.ext
    · simp only [poolRes, userRes, join, maskRes, empty, start]
      rw [RA.unit_r]
      exact (RA.comm RA.unit u).trans (RA.unit_r u)
    · simp only [poolRes, userRes, join, maskRes, empty, start,
        Exclusive.merge]
      congr 1
      funext j c
      apply propext
      simp
    · funext j c
      simp only [poolRes, userRes, join, maskRes, empty, start]
      simp
    · funext m d
      simp only [poolRes, userRes, join, maskRes, empty, start]
      simp
    · funext i
      simp only [poolRes, userRes, join, maskRes, empty, start]
      have hb : CoPsetRaw.ElemOf i (⊤ : CoPset).tree = true := by
        rw [hTop]
        have h : i ∈ CoPset.full := CoPset.mem_full
        change CoPsetRaw.ElemOf i CoPset.full.tree = true at h
        exact h
      simp [hb]
    · funext i
      simp only [poolRes, userRes, join, maskRes, empty, start]
  change Extends (RA.op poolRes userRes) (start u)
  rw [← hjoin]
  exact extends_refl _

end Noel.Vault
