import Noel.Vault.Resource
import Noel.Core.Mask

/-! Each store defines the masked update for one world. -/
namespace Noel.Vault
open Iris.Std Connectives
open scoped Noel.Logic

local instance sepAssociative {A : Type} [BI A] :
    Std.Associative (fun P Q : A => Connectives.sep P Q) where
  assoc := fun _ _ _ => BI.assoc

local instance sepCommutative {A : Type} [BI A] :
    Std.Commutative (fun P Q : A => Connectives.sep P Q) where
  comm := fun _ _ => BI.comm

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

private theorem foldr_sep_perm {A X : Type} [BI A] (f : X → A) {l₁ l₂ : List X}
    (h : l₁.Perm l₂) :
    l₁.foldr (fun x acc => f x ∗ₙ acc) (emp : A) =
      l₂.foldr (fun x acc => f x ∗ₙ acc) (emp : A) := by
  induction h with
  | nil => rfl
  | cons x h ih =>
      simp only [List.foldr_cons]
      rw [ih]
  | swap x y l =>
      simp only [List.foldr_cons]
      rw [← BI.assoc, BI.comm (P := f y) (Q := f x), BI.assoc]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

private theorem exists_perm_cons_of_mem {α : Type} {a : α} :
    ∀ {l : List α}, a ∈ l → ∃ rest, l.Perm (a :: rest) := by
  intro l h
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      rcases List.mem_cons.mp h with rfl | hxs
      · exact ⟨xs, List.Perm.refl _⟩
      · obtain ⟨rest, hperm⟩ := ih hxs
        exact ⟨x :: rest, (hperm.cons x).trans (List.Perm.swap a x rest)⟩

private abbrev row (S : Store U R) (i : Pos) (c : Formula U) : Assertion R :=
  (S.masks.en {i} ∨ₙ (S.dis i ∗ₙ S.vault.denote c))

private abbrev rows (S : Store U R) (t : List (Pos × Formula U)) : Assertion R :=
  t.foldr (fun r acc => row S r.1 r.2 ∗ₙ acc) emp

private theorem rows_perm (S : Store U R) {l₁ l₂ : List (Pos × Formula U)}
    (h : l₁.Perm l₂) : rows S l₁ = rows S l₂ :=
  foldr_sep_perm (fun r => row S r.1 r.2) h

private theorem rows_split (S : Store U R) {t rest : List (Pos × Formula U)}
    {i : Pos} {c : Formula U} (h : t.Perm ((i, c) :: rest)) :
    rows S t = (row S i c ∗ₙ rows S rest) := by
  rw [rows_perm S h]
  rfl

private theorem use_pure_left {p : Prop} {A C Y : Assertion R}
    (h : A ⊢ₙ Connectives.pure p) (k : p → A ∗ₙ C ⊢ₙ Y) :
    A ∗ₙ C ⊢ₙ Y := by
  intro r hr
  have hA : A.holds r :=
    (BI.sep_left_affine (P := A) (Q := C)) r hr
  have hp : p := h r hA
  exact k hp r hr

private theorem pure_left_elim {p : Prop} {P Y : Assertion R}
    (k : p → P ⊢ₙ Y) : Connectives.pure p ∗ₙ P ⊢ₙ Y := by
  intro r hr
  have hp : p :=
    (BI.sep_left_affine (P := Connectives.pure p) (Q := P)) r hr
  have hP : P.holds r :=
    (BI.sep_right_affine (P := Connectives.pure p) (Q := P)) r hr
  exact k hp r hP

private theorem pure_insert {p : Prop} (hp : p) (P : Assertion R) :
    P ⊢ₙ Connectives.pure p ∗ₙ P := by
  intro r hr
  refine ⟨⟨RA.unit, RA.unit_ok⟩, r, ?_, hp, hr⟩
  exact ⟨RA.unit, by rw [RA.unit_r, RA.comm, RA.unit_r]⟩

private theorem diff_union_nclose {E N : CoPset} (h : N ⊆ E) :
    (E \ N) ∪ N = E := by
  apply CoPset.ext
  intro p
  rw [CoPset.in_union, CoPset.in_diff]
  constructor
  · rintro (⟨hp, _⟩ | hp)
    · exact hp
    · exact h p hp
  · intro hp
    by_cases hpN : p ∈ N
    · exact Or.inr hpN
    · exact Or.inl ⟨hp, hpN⟩

private theorem diff_disjoint {E N : CoPset} : (E \ N) ## N := by
  intro p h
  rw [CoPset.in_diff] at h
  exact h.1.2 h.2

private theorem singleton_union_diff {N : CoPset} {i : Pos} (hi : i ∈ N) :
    ({i} : CoPset) ∪ (N \ {i}) = N := by
  apply CoPset.ext
  intro p
  simp only [CoPset.in_union, CoPset.in_singleton, CoPset.in_diff]
  constructor
  · rintro (rfl | ⟨hpN, _⟩)
    · exact hi
    · exact hpN
  · intro hpN
    by_cases hpi : p = i
    · exact Or.inl hpi
    · exact Or.inr ⟨hpN, hpi⟩

private theorem singleton_disjoint_diff (N : CoPset) (i : Pos) :
    ({i} : CoPset) ## (N \ {i}) := by
  intro p h
  simp only [CoPset.in_diff, CoPset.in_singleton] at h
  exact h.2.2 h.1

private theorem en_split {E F : CoPset} (h : E ## F) :
    S.masks.en (E ∪ F) ⊢ₙ S.masks.en E ∗ₙ S.masks.en F := by
  have he : (Connectives.pure (E ## F) : Assertion R) = emp := BI.pure_eq_emp h
  refine Complete.trans ?_ (S.masks.combine E F).mpr
  rw [he]
  exact BI.emp_sep.mpr

private theorem en_merge {E F : CoPset} (h : E ## F) :
    S.masks.en E ∗ₙ S.masks.en F ⊢ₙ S.masks.en (E ∪ F) := by
  have he : (Connectives.pure (E ## F) : Assertion R) = emp := BI.pure_eq_emp h
  refine Complete.trans (S.masks.combine E F).mp ?_
  rw [he]
  exact BI.emp_sep.mp

private theorem en_split3 {E N : CoPset} {i : Pos} (h : N ⊆ E) (hi : i ∈ N) :
    S.masks.en E ⊢ₙ
      S.masks.en (E \ N) ∗ₙ (S.masks.en {i} ∗ₙ S.masks.en (N \ {i})) := by
  have hEq : S.masks.en E = S.masks.en ((E \ N) ∪ N) := by
    rw [diff_union_nclose h]
  rw [hEq]
  have hN : S.masks.en N ⊢ₙ S.masks.en {i} ∗ₙ S.masks.en (N \ {i}) := by
    have hEqN : S.masks.en N = S.masks.en ({i} ∪ (N \ {i})) := by
      rw [singleton_union_diff hi]
    rw [hEqN]
    exact en_split S (singleton_disjoint_diff N i)
  exact Complete.trans (en_split S diff_disjoint) (BI.sep_right hN)

private theorem en_merge3 {E N : CoPset} {i : Pos} (h : N ⊆ E) (hi : i ∈ N) :
    S.masks.en (E \ N) ∗ₙ (S.masks.en {i} ∗ₙ S.masks.en (N \ {i})) ⊢ₙ
      S.masks.en E := by
  have hEq : S.masks.en E = S.masks.en ((E \ N) ∪ N) := by
    rw [diff_union_nclose h]
  rw [hEq]
  have hN : S.masks.en {i} ∗ₙ S.masks.en (N \ {i}) ⊢ₙ S.masks.en N := by
    have hEqN : S.masks.en N = S.masks.en ({i} ∪ (N \ {i})) := by
      rw [singleton_union_diff hi]
    rw [hEqN]
    exact en_merge S (singleton_disjoint_diff N i)
  exact Complete.trans (BI.sep_right hN) (en_merge S diff_disjoint)

private theorem en_self_conflict (i : Pos) :
    S.masks.en {i} ∗ₙ S.masks.en {i} ⊢ₙ Connectives.pure False := by
  have hdiag : ¬ (({i} : CoPset) ## ({i} : CoPset)) := by
    intro hd
    exact hd i ⟨(CoPset.in_singleton (p := i) (q := i)).mpr rfl,
      (CoPset.in_singleton (p := i) (q := i)).mpr rfl⟩
  refine Complete.trans ?_ (BI.pure_mono (p := ({i} : CoPset) ## {i}) (q := False)
    (fun h => absurd h hdiag))
  refine Complete.trans (S.masks.combine {i} {i}).mp ?_
  exact BI.sep_left_affine
    (P := Connectives.pure (({i} : CoPset) ## {i}))
    (Q := S.masks.en ({i} ∪ {i}))

private theorem row_open (i : Pos) (c : Formula U) :
    row S i c ∗ₙ S.masks.en {i} ⊢ₙ
      (S.vault.denote c ∗ₙ S.dis i) ∗ₙ row S i c := by
  have hres : row S i c ∗ₙ S.masks.en {i} ⊢ₙ
      (S.dis i ∗ₙ S.vault.denote c) ∗ₙ S.masks.en {i} :=
    BI.or_resolve_right
      (P := S.masks.en {i}) (Q := S.dis i ∗ₙ S.vault.denote c)
      (C := S.masks.en {i}) (S.en_self_conflict i)
  have hmap : (S.dis i ∗ₙ S.vault.denote c) ∗ₙ S.masks.en {i} ⊢ₙ
      (S.vault.denote c ∗ₙ S.dis i) ∗ₙ
        (S.masks.en {i} ∨ₙ (S.dis i ∗ₙ S.vault.denote c)) :=
    BI.sep_mono
      (BI.sep_symm (P := S.dis i) (Q := S.vault.denote c))
      (BI.or_intro_l (P := S.masks.en {i}) (Q := S.dis i ∗ₙ S.vault.denote c))
  exact Complete.trans hres hmap

private theorem open_table (ok : S.Valid) {E : CoPset} {N : Namespace} (hN : nclose N ⊆ E)
    {i : Pos} (hi : i ∈ nclose N) (c : Formula U)
    (t : List (Pos × Formula U)) :
    (S.vault.authority t ∗ₙ S.vault.handle i c) ∗ₙ
      (rows S t ∗ₙ S.masks.en E) ⊢ₙ
    (S.vault.authority t ∗ₙ rows S t) ∗ₙ
      (S.masks.en (E \ nclose N) ∗ₙ
        (S.vault.denote c ∗ₙ
          (S.vault.handle i c ∗ₙ (S.dis i ∗ₙ S.masks.en (nclose N \ {i}))))) := by
  refine use_pure_left (A := S.vault.authority t ∗ₙ S.vault.handle i c)
    (C := rows S t ∗ₙ S.masks.en E) (ok.lookup t i c) ?_
  intro hmem
  obtain ⟨rest, hperm⟩ := exists_perm_cons_of_mem hmem
  rw [rows_split S hperm]
  -- input: (auth ∗ handle) ∗ ((row ∗ rows rest) ∗ en E)
  -- target: (auth ∗ (row ∗ rows rest)) ∗ (en F ∗ (D ∗ (handle ∗ (dis ∗ en G))))
  let A : Assertion R := S.vault.authority t
  let H : Assertion R := S.vault.handle i c
  let R0 : Assertion R := row S i c
  let T : Assertion R := rows S rest
  let F : Assertion R := S.masks.en (E \ nclose N)
  let I : Assertion R := S.masks.en {i}
  let G : Assertion R := S.masks.en (nclose N \ {i})
  let D : Assertion R := S.vault.denote c
  let Q : Assertion R := S.dis i
  have hen : S.masks.en E ⊢ₙ F ∗ₙ (I ∗ₙ G) := S.en_split3 hN hi
  have hrow : R0 ∗ₙ I ⊢ₙ (D ∗ₙ Q) ∗ₙ R0 := S.row_open i c
  -- Step 1: push hen into the context.
  have step1 : (A ∗ₙ H) ∗ₙ ((R0 ∗ₙ T) ∗ₙ S.masks.en E) ⊢ₙ
      (A ∗ₙ H) ∗ₙ ((R0 ∗ₙ T) ∗ₙ (F ∗ₙ (I ∗ₙ G))) :=
    BI.sep_right (BI.sep_right hen)
  -- Step 2: rearrange so hrow applies to R0 ∗ I.
  have eq2 : ((A ∗ₙ H) ∗ₙ ((R0 ∗ₙ T) ∗ₙ (F ∗ₙ (I ∗ₙ G)))) =
      ((R0 ∗ₙ I) ∗ₙ ((A ∗ₙ T) ∗ₙ (F ∗ₙ (H ∗ₙ G)))) := by
    ac_rfl
  have step2 : (A ∗ₙ H) ∗ₙ ((R0 ∗ₙ T) ∗ₙ (F ∗ₙ (I ∗ₙ G))) ⊢ₙ
      ((R0 ∗ₙ I) ∗ₙ ((A ∗ₙ T) ∗ₙ (F ∗ₙ (H ∗ₙ G)))) := by
    rw [eq2]
    exact Complete.refl
  have step3 : ((R0 ∗ₙ I) ∗ₙ ((A ∗ₙ T) ∗ₙ (F ∗ₙ (H ∗ₙ G)))) ⊢ₙ
      (((D ∗ₙ Q) ∗ₙ R0) ∗ₙ ((A ∗ₙ T) ∗ₙ (F ∗ₙ (H ∗ₙ G)))) :=
    BI.sep_left hrow
  have eq4 : ((((D ∗ₙ Q) ∗ₙ R0) ∗ₙ ((A ∗ₙ T) ∗ₙ (F ∗ₙ (H ∗ₙ G))))) =
      ((A ∗ₙ (R0 ∗ₙ T)) ∗ₙ (F ∗ₙ (D ∗ₙ (H ∗ₙ (Q ∗ₙ G))))) := by
    ac_rfl
  have step4 : (((D ∗ₙ Q) ∗ₙ R0) ∗ₙ ((A ∗ₙ T) ∗ₙ (F ∗ₙ (H ∗ₙ G)))) ⊢ₙ
      ((A ∗ₙ (R0 ∗ₙ T)) ∗ₙ (F ∗ₙ (D ∗ₙ (H ∗ₙ (Q ∗ₙ G))))) := by
    rw [eq4]
    exact Complete.refl
  exact Complete.trans step1 (Complete.trans step2 (Complete.trans step3 step4))

private abbrev wsatAt (S : Store U R) (t : List (Pos × Formula U)) : Assertion R :=
  Connectives.pure (t.map Prod.fst).Nodup ∗ₙ
    (S.vault.authority t ∗ₙ rows S t)

private theorem wsat_eq (S : Store U R) :
    S.vault.wsat S.masks.en S.dis = someOf (wsatAt S) := rfl

private theorem open_pool (ok : S.Valid) {E : CoPset} {N : Namespace}
    (hN : nclose N ⊆ E) {i : Pos} (hi : i ∈ nclose N) (c : Formula U) :
    S.vault.handle i c ∗ₙ S.pool E ⊢ₙ
    S.pool (E \ nclose N) ∗ₙ
      (S.vault.denote c ∗ₙ
        (S.vault.handle i c ∗ₙ (S.dis i ∗ₙ S.masks.en (nclose N \ {i})))) := by
  unfold pool
  rw [wsat_eq S]
  have hEqIn : (S.vault.handle i c ∗ₙ
        (someOf (wsatAt S) ∗ₙ S.masks.en E)) =
      (someOf (wsatAt S) ∗ₙ (S.vault.handle i c ∗ₙ S.masks.en E)) := by ac_rfl
  refine Complete.trans (BI.entails_of_eq hEqIn) ?_
  apply BI.some_left_elim
  intro t
  have hEqT : (wsatAt S t ∗ₙ (S.vault.handle i c ∗ₙ S.masks.en E)) =
      (Connectives.pure (t.map Prod.fst).Nodup ∗ₙ
        ((S.vault.authority t ∗ₙ S.vault.handle i c) ∗ₙ
          (rows S t ∗ₙ S.masks.en E))) := by
    unfold wsatAt
    ac_rfl
  have stepOpen : (Connectives.pure (t.map Prod.fst).Nodup ∗ₙ
        ((S.vault.authority t ∗ₙ S.vault.handle i c) ∗ₙ
          (rows S t ∗ₙ S.masks.en E))) ⊢ₙ
      (Connectives.pure (t.map Prod.fst).Nodup ∗ₙ
        ((S.vault.authority t ∗ₙ rows S t) ∗ₙ
          (S.masks.en (E \ nclose N) ∗ₙ
            (S.vault.denote c ∗ₙ
              (S.vault.handle i c ∗ₙ
                (S.dis i ∗ₙ S.masks.en (nclose N \ {i}))))))) :=
    BI.sep_right (S.open_table ok hN hi c t)
  have hwsat : (Connectives.pure (t.map Prod.fst).Nodup ∗ₙ
        (S.vault.authority t ∗ₙ rows S t)) ⊢ₙ S.vault.wsat S.masks.en S.dis := by
    rw [wsat_eq S]
    exact BI.some_intro (F := wsatAt S) t
  have stepWsat : (Connectives.pure (t.map Prod.fst).Nodup ∗ₙ
        ((S.vault.authority t ∗ₙ rows S t) ∗ₙ
          (S.masks.en (E \ nclose N) ∗ₙ
            (S.vault.denote c ∗ₙ
              (S.vault.handle i c ∗ₙ
                (S.dis i ∗ₙ S.masks.en (nclose N \ {i}))))))) ⊢ₙ
      (S.vault.wsat S.masks.en S.dis ∗ₙ
        (S.masks.en (E \ nclose N) ∗ₙ
          (S.vault.denote c ∗ₙ
            (S.vault.handle i c ∗ₙ
              (S.dis i ∗ₙ S.masks.en (nclose N \ {i})))))) := by
    have hEq : (Connectives.pure (t.map Prod.fst).Nodup ∗ₙ
        ((S.vault.authority t ∗ₙ rows S t) ∗ₙ
          (S.masks.en (E \ nclose N) ∗ₙ
            (S.vault.denote c ∗ₙ
              (S.vault.handle i c ∗ₙ
                (S.dis i ∗ₙ S.masks.en (nclose N \ {i}))))))) =
        ((Connectives.pure (t.map Prod.fst).Nodup ∗ₙ
          (S.vault.authority t ∗ₙ rows S t)) ∗ₙ
          (S.masks.en (E \ nclose N) ∗ₙ
            (S.vault.denote c ∗ₙ
              (S.vault.handle i c ∗ₙ
                (S.dis i ∗ₙ S.masks.en (nclose N \ {i})))))) := by ac_rfl
    refine Complete.trans (BI.entails_of_eq hEq) ?_
    exact BI.sep_left hwsat
  have hEqOut : (S.vault.wsat S.masks.en S.dis ∗ₙ
        (S.masks.en (E \ nclose N) ∗ₙ
          (S.vault.denote c ∗ₙ
            (S.vault.handle i c ∗ₙ
              (S.dis i ∗ₙ S.masks.en (nclose N \ {i})))))) =
      (S.pool (E \ nclose N) ∗ₙ
        (S.vault.denote c ∗ₙ
          (S.vault.handle i c ∗ₙ
            (S.dis i ∗ₙ S.masks.en (nclose N \ {i}))))) := by
    unfold pool
    ac_rfl
  exact Complete.trans (BI.entails_of_eq hEqT)
    (Complete.trans stepOpen
      (Complete.trans stepWsat (BI.entails_of_eq hEqOut)))

private theorem disable_conflict (ok : S.Valid) (i : Pos) (D : Assertion R) :
    (S.dis i ∗ₙ D) ∗ₙ S.dis i ⊢ₙ Connectives.pure False := by
  have hEq : (((S.dis i ∗ₙ D) ∗ₙ S.dis i)) =
      ((S.dis i ∗ₙ S.dis i) ∗ₙ D) := by ac_rfl
  rw [hEq]
  exact Complete.trans
    (BI.sep_left_affine (P := S.dis i ∗ₙ S.dis i) (Q := D))
    (ok.disable_once i)

private theorem row_close (ok : S.Valid) (i : Pos) (c : Formula U) :
    row S i c ∗ₙ S.dis i ⊢ₙ S.masks.en {i} ∗ₙ S.dis i :=
  BI.or_resolve_left
    (P := S.masks.en {i}) (Q := S.dis i ∗ₙ S.vault.denote c)
    (C := S.dis i) (disable_conflict S ok i (S.vault.denote c))

private theorem close_table (ok : S.Valid) {E : CoPset} {N : Namespace}
    (hN : nclose N ⊆ E) {i : Pos} (hi : i ∈ nclose N) (c : Formula U)
    (t' : List (Pos × Formula U)) :
    (S.vault.authority t' ∗ₙ S.vault.handle i c) ∗ₙ
      (S.vault.denote c ∗ₙ
        (S.dis i ∗ₙ (S.masks.en (nclose N \ {i}) ∗ₙ
          (rows S t' ∗ₙ S.masks.en (E \ nclose N))))) ⊢ₙ
    (S.vault.authority t' ∗ₙ rows S t') ∗ₙ S.masks.en E := by
  refine use_pure_left (A := S.vault.authority t' ∗ₙ S.vault.handle i c)
    (C := S.vault.denote c ∗ₙ
      (S.dis i ∗ₙ (S.masks.en (nclose N \ {i}) ∗ₙ
        (rows S t' ∗ₙ S.masks.en (E \ nclose N)))))
    (ok.lookup t' i c) ?_
  intro hmem
  obtain ⟨rest, hperm⟩ := exists_perm_cons_of_mem hmem
  rw [rows_split S hperm]
  let A : Assertion R := S.vault.authority t'
  let H : Assertion R := S.vault.handle i c
  let D : Assertion R := S.vault.denote c
  let Q : Assertion R := S.dis i
  let G : Assertion R := S.masks.en (nclose N \ {i})
  let R0 : Assertion R := row S i c
  let T : Assertion R := rows S rest
  let F : Assertion R := S.masks.en (E \ nclose N)
  let I : Assertion R := S.masks.en {i}
  have hdropH : (A ∗ₙ H) ∗ₙ (D ∗ₙ (Q ∗ₙ (G ∗ₙ ((R0 ∗ₙ T) ∗ₙ F)))) ⊢ₙ
      A ∗ₙ (D ∗ₙ (Q ∗ₙ (G ∗ₙ ((R0 ∗ₙ T) ∗ₙ F)))) :=
    BI.sep_left (BI.sep_left_affine (P := A) (Q := H))
  refine Complete.trans hdropH ?_
  have eq1 : (A ∗ₙ (D ∗ₙ (Q ∗ₙ (G ∗ₙ ((R0 ∗ₙ T) ∗ₙ F))))) =
      ((R0 ∗ₙ Q) ∗ₙ (A ∗ₙ (D ∗ₙ (G ∗ₙ (T ∗ₙ F))))) := by ac_rfl
  refine Complete.trans (BI.entails_of_eq eq1) ?_
  have stepRow : ((R0 ∗ₙ Q) ∗ₙ (A ∗ₙ (D ∗ₙ (G ∗ₙ (T ∗ₙ F))))) ⊢ₙ
      ((I ∗ₙ Q) ∗ₙ (A ∗ₙ (D ∗ₙ (G ∗ₙ (T ∗ₙ F))))) :=
    BI.sep_left (S.row_close ok i c)
      (R := A ∗ₙ (D ∗ₙ (G ∗ₙ (T ∗ₙ F))))
  refine Complete.trans stepRow ?_
  have eq2 : (((I ∗ₙ Q) ∗ₙ (A ∗ₙ (D ∗ₙ (G ∗ₙ (T ∗ₙ F))))) =
      ((Q ∗ₙ D) ∗ₙ (A ∗ₙ (T ∗ₙ ((I ∗ₙ G) ∗ₙ F))))) := by ac_rfl
  refine Complete.trans (BI.entails_of_eq eq2) ?_
  have hrowBuild : Q ∗ₙ D ⊢ₙ R0 :=
    BI.or_intro_r (P := I) (Q := Q ∗ₙ D)
  have stepBuild : (Q ∗ₙ D) ∗ₙ (A ∗ₙ (T ∗ₙ ((I ∗ₙ G) ∗ₙ F))) ⊢ₙ
      R0 ∗ₙ (A ∗ₙ (T ∗ₙ ((I ∗ₙ G) ∗ₙ F))) :=
    BI.sep_left hrowBuild (R := A ∗ₙ (T ∗ₙ ((I ∗ₙ G) ∗ₙ F)))
  refine Complete.trans stepBuild ?_
  have hmask : (I ∗ₙ G) ∗ₙ F ⊢ₙ S.masks.en E := by
    have hEq : (((I ∗ₙ G) ∗ₙ F)) = (F ∗ₙ (I ∗ₙ G)) := by ac_rfl
    exact Complete.trans (BI.entails_of_eq hEq) (S.en_merge3 hN hi)
  have stepMask : R0 ∗ₙ (A ∗ₙ (T ∗ₙ ((I ∗ₙ G) ∗ₙ F))) ⊢ₙ
      R0 ∗ₙ (A ∗ₙ (T ∗ₙ S.masks.en E)) :=
    BI.sep_right (BI.sep_right (BI.sep_right hmask))
  refine Complete.trans stepMask ?_
  have eq3 : (R0 ∗ₙ (A ∗ₙ (T ∗ₙ S.masks.en E))) =
      ((A ∗ₙ (R0 ∗ₙ T)) ∗ₙ S.masks.en E) := by ac_rfl
  exact BI.entails_of_eq eq3

private theorem close_pool (ok : S.Valid) {E : CoPset} {N : Namespace}
    (hN : nclose N ⊆ E) {i : Pos} (hi : i ∈ nclose N) (c : Formula U) :
    (S.vault.handle i c ∗ₙ (S.dis i ∗ₙ S.masks.en (nclose N \ {i}))) ∗ₙ
      (S.vault.denote c ∗ₙ S.pool (E \ nclose N)) ⊢ₙ S.pool E := by
  unfold pool
  rw [wsat_eq S]
  have hEqIn : ((S.vault.handle i c ∗ₙ
        (S.dis i ∗ₙ S.masks.en (nclose N \ {i}))) ∗ₙ
      (S.vault.denote c ∗ₙ (someOf (wsatAt S) ∗ₙ S.masks.en (E \ nclose N)))) =
      (someOf (wsatAt S) ∗ₙ
        ((S.vault.handle i c ∗ₙ (S.dis i ∗ₙ S.masks.en (nclose N \ {i}))) ∗ₙ
          (S.vault.denote c ∗ₙ S.masks.en (E \ nclose N)))) := by ac_rfl
  refine Complete.trans (BI.entails_of_eq hEqIn) ?_
  apply BI.some_left_elim
  intro t'
  have hEqT : (wsatAt S t' ∗ₙ
        ((S.vault.handle i c ∗ₙ (S.dis i ∗ₙ S.masks.en (nclose N \ {i}))) ∗ₙ
          (S.vault.denote c ∗ₙ S.masks.en (E \ nclose N)))) =
      (Connectives.pure (t'.map Prod.fst).Nodup ∗ₙ
        ((S.vault.authority t' ∗ₙ S.vault.handle i c) ∗ₙ
          (S.vault.denote c ∗ₙ
            (S.dis i ∗ₙ (S.masks.en (nclose N \ {i}) ∗ₙ
              (rows S t' ∗ₙ S.masks.en (E \ nclose N))))))) := by
    unfold wsatAt
    ac_rfl
  have stepClose : (Connectives.pure (t'.map Prod.fst).Nodup ∗ₙ
        ((S.vault.authority t' ∗ₙ S.vault.handle i c) ∗ₙ
          (S.vault.denote c ∗ₙ
            (S.dis i ∗ₙ (S.masks.en (nclose N \ {i}) ∗ₙ
              (rows S t' ∗ₙ S.masks.en (E \ nclose N))))))) ⊢ₙ
      (Connectives.pure (t'.map Prod.fst).Nodup ∗ₙ
        ((S.vault.authority t' ∗ₙ rows S t') ∗ₙ S.masks.en E)) :=
    BI.sep_right (S.close_table ok hN hi c t')
  have hwsat : (Connectives.pure (t'.map Prod.fst).Nodup ∗ₙ
        (S.vault.authority t' ∗ₙ rows S t')) ⊢ₙ S.vault.wsat S.masks.en S.dis := by
    rw [wsat_eq S]
    exact BI.some_intro (F := wsatAt S) t'
  have stepWsat : (Connectives.pure (t'.map Prod.fst).Nodup ∗ₙ
        ((S.vault.authority t' ∗ₙ rows S t') ∗ₙ S.masks.en E)) ⊢ₙ
      (S.vault.wsat S.masks.en S.dis ∗ₙ S.masks.en E) := by
    have hEq : (Connectives.pure (t'.map Prod.fst).Nodup ∗ₙ
          ((S.vault.authority t' ∗ₙ rows S t') ∗ₙ S.masks.en E)) =
        ((Connectives.pure (t'.map Prod.fst).Nodup ∗ₙ
          (S.vault.authority t' ∗ₙ rows S t')) ∗ₙ S.masks.en E) := by ac_rfl
    refine Complete.trans (BI.entails_of_eq hEq) ?_
    exact BI.sep_left hwsat
  have hEqOut : (S.vault.wsat S.masks.en S.dis ∗ₙ S.masks.en E) = S.pool E := by
    unfold pool
    rfl
  exact Complete.trans (BI.entails_of_eq hEqT)
    (Complete.trans stepClose
      (Complete.trans stepWsat (BI.entails_of_eq hEqOut)))

private theorem close_wand (ok : S.Valid) {E : CoPset} {N : Namespace}
    (hN : nclose N ⊆ E) {i : Pos} (hi : i ∈ nclose N) (c : Formula U) :
    (S.vault.handle i c ∗ₙ (S.dis i ∗ₙ S.masks.en (nclose N \ {i}))) ⊢ₙ
      S.vault.denote c -∗ₙ S.shift (E \ nclose N) E emp := by
  rw [shift_eq]
  apply BI.wand_intro
  apply BI.wand_intro
  have hEq : (((S.vault.handle i c ∗ₙ
        (S.dis i ∗ₙ S.masks.en (nclose N \ {i}))) ∗ₙ
      S.vault.denote c) ∗ₙ S.pool (E \ nclose N)) =
      ((S.vault.handle i c ∗ₙ (S.dis i ∗ₙ S.masks.en (nclose N \ {i}))) ∗ₙ
        (S.vault.denote c ∗ₙ S.pool (E \ nclose N))) := by ac_rfl
  refine Complete.trans (BI.entails_of_eq hEq) ?_
  refine Complete.trans (S.close_pool ok hN hi c) ?_
  exact Complete.trans BI.sep_emp.mpr (BasicUpdate.intro (P := S.pool E ∗ₙ emp))

private theorem access_code (ok : S.Valid) {E : CoPset} {N : Namespace}
    (hN : nclose N ⊆ E) (c : Formula U) :
    S.vault.token N c ⊢ₙ S.shift E (E \ nclose N)
      (S.vault.denote c ∗ₙ
        (S.vault.denote c -∗ₙ S.shift (E \ nclose N) E emp)) := by
  unfold Vault.token
  apply BI.some_elim
  intro i
  refine pure_left_elim (P := S.vault.handle i c) ?_
  intro hi
  rw [shift_eq]
  apply BI.wand_intro
  have hopen := S.open_pool ok hN hi c
  have hclose := S.close_wand ok hN hi c
  have hcombine : S.pool (E \ nclose N) ∗ₙ
        (S.vault.denote c ∗ₙ
          (S.vault.handle i c ∗ₙ (S.dis i ∗ₙ S.masks.en (nclose N \ {i})))) ⊢ₙ
      S.pool (E \ nclose N) ∗ₙ
        (S.vault.denote c ∗ₙ
          (S.vault.denote c -∗ₙ S.shift (E \ nclose N) E emp)) :=
    BI.sep_right (BI.sep_right hclose)
  exact Complete.trans
    (Complete.trans hopen hcombine)
    (BasicUpdate.intro (P := S.pool (E \ nclose N) ∗ₙ
      (S.vault.denote c ∗ₙ
        (S.vault.denote c -∗ₙ S.shift (E \ nclose N) E emp))))

/-- Exchange one closed row for its token and the linear close wand. -/
theorem access (ok : S.Valid) {E : CoPset} {N : Namespace} (h : nclose N ⊆ E)
    (P : Assertion R) [S.vault.Rep P] :
    S.vault.inv N P ⊢ₙ S.shift E (E \ nclose N)
      (P ∗ₙ (P -∗ₙ S.shift (E \ nclose N) E emp)) := by
  rename_i r
  cases r with
  | mk c hc =>
    change S.vault.token N c ⊢ₙ S.shift E (E \ nclose N)
      (P ∗ₙ (P -∗ₙ S.shift (E \ nclose N) E emp))
    rw [← hc]
    exact S.access_code ok h c

private theorem alloc_step {E : CoPset} {N : Namespace} {i : Pos}
    (c : Formula U) (t : List (Pos × Formula U)) :
    (Connectives.pure (i ∈ nclose N ∧ i ∉ t.map Prod.fst) ∗ₙ
      (S.vault.authority ((i, c) :: t) ∗ₙ
        (S.vault.handle i c ∗ₙ S.dis i))) ∗ₙ
    (Connectives.pure (t.map Prod.fst).Nodup ∗ₙ
      (rows S t ∗ₙ (S.vault.denote c ∗ₙ S.masks.en E))) ⊢ₙ
    (S.vault.wsat S.masks.en S.dis ∗ₙ S.masks.en E) ∗ₙ
      (someOf fun j : Pos =>
        Connectives.pure (j ∈ nclose N) ∗ₙ S.vault.handle j c) := by
  let pnew : Prop := i ∈ nclose N ∧ i ∉ t.map Prod.fst
  let pold : Prop := (t.map Prod.fst).Nodup
  let rest : Assertion R :=
    S.vault.authority ((i, c) :: t) ∗ₙ
      (S.vault.handle i c ∗ₙ
        (S.dis i ∗ₙ
          (rows S t ∗ₙ (S.vault.denote c ∗ₙ S.masks.en E))))
  have hEq0 : ((Connectives.pure (i ∈ nclose N ∧ i ∉ t.map Prod.fst) ∗ₙ
      (S.vault.authority ((i, c) :: t) ∗ₙ
        (S.vault.handle i c ∗ₙ S.dis i))) ∗ₙ
    (Connectives.pure (t.map Prod.fst).Nodup ∗ₙ
      (rows S t ∗ₙ (S.vault.denote c ∗ₙ S.masks.en E)))) =
      (Connectives.pure pnew ∗ₙ (Connectives.pure pold ∗ₙ rest)) := by
    dsimp only [pnew, pold, rest]
    ac_rfl
  refine Complete.trans (BI.entails_of_eq hEq0) ?_
  refine pure_left_elim (P := Connectives.pure (t.map Prod.fst).Nodup ∗ₙ rest) ?_
  intro hpnew
  refine pure_left_elim (P := rest) ?_
  intro hpold
  have hNodupNew : ((((i, c) :: t).map Prod.fst).Nodup) := by
    change (i :: t.map Prod.fst).Nodup
    exact List.nodup_cons.mpr ⟨hpnew.2, hpold⟩
  have hTok : S.vault.handle i c ⊢ₙ
      (someOf fun j : Pos =>
        Connectives.pure (j ∈ nclose N) ∗ₙ S.vault.handle j c) := by
    refine Complete.trans (pure_insert hpnew.1 (S.vault.handle i c)) ?_
    exact BI.some_intro (F := fun j : Pos =>
      Connectives.pure (j ∈ nclose N) ∗ₙ S.vault.handle j c) i
  have hRowEnt : S.dis i ∗ₙ S.vault.denote c ⊢ₙ row S i c :=
    BI.or_intro_r (P := S.masks.en {i})
      (Q := S.dis i ∗ₙ S.vault.denote c)
  have hRowsTnew : S.dis i ∗ₙ (S.vault.denote c ∗ₙ rows S t) ⊢ₙ
      rows S ((i, c) :: t) := by
    have hEq : (S.dis i ∗ₙ (S.vault.denote c ∗ₙ rows S t)) =
        ((S.dis i ∗ₙ S.vault.denote c) ∗ₙ rows S t) := by ac_rfl
    refine Complete.trans (BI.entails_of_eq hEq) ?_
    change ((S.dis i ∗ₙ S.vault.denote c) ∗ₙ rows S t) ⊢ₙ
      row S i c ∗ₙ rows S t
    exact BI.sep_left hRowEnt (R := rows S t)
  have hWsatAt : S.vault.authority ((i, c) :: t) ∗ₙ
      (S.dis i ∗ₙ (S.vault.denote c ∗ₙ rows S t)) ⊢ₙ
      S.vault.wsat S.masks.en S.dis := by
    have hAr : S.vault.authority ((i, c) :: t) ∗ₙ
        (S.dis i ∗ₙ (S.vault.denote c ∗ₙ rows S t)) ⊢ₙ
        S.vault.authority ((i, c) :: t) ∗ₙ rows S ((i, c) :: t) :=
      BI.sep_right hRowsTnew
    have hPure := pure_insert hNodupNew
      (S.vault.authority ((i, c) :: t) ∗ₙ rows S ((i, c) :: t))
    have hSome : (Connectives.pure (((i, c) :: t).map Prod.fst).Nodup ∗ₙ
          (S.vault.authority ((i, c) :: t) ∗ₙ rows S ((i, c) :: t))) ⊢ₙ
        S.vault.wsat S.masks.en S.dis := by
      rw [wsat_eq S]
      exact BI.some_intro (F := wsatAt S) ((i, c) :: t)
    exact Complete.trans hAr (Complete.trans hPure hSome)
  have hEqRest : rest =
      ((S.vault.authority ((i, c) :: t) ∗ₙ
          (S.dis i ∗ₙ (S.vault.denote c ∗ₙ rows S t))) ∗ₙ
        (S.masks.en E ∗ₙ S.vault.handle i c)) := by
    dsimp only [rest]
    ac_rfl
  refine Complete.trans (BI.entails_of_eq hEqRest) ?_
  have hCombined : ((S.vault.authority ((i, c) :: t) ∗ₙ
          (S.dis i ∗ₙ (S.vault.denote c ∗ₙ rows S t))) ∗ₙ
        (S.masks.en E ∗ₙ S.vault.handle i c)) ⊢ₙ
      (S.vault.wsat S.masks.en S.dis ∗ₙ
        (S.masks.en E ∗ₙ
          (someOf fun j : Pos =>
            Connectives.pure (j ∈ nclose N) ∗ₙ S.vault.handle j c))) :=
    BI.sep_mono hWsatAt (BI.sep_right hTok)
  refine Complete.trans hCombined ?_
  have hEqOut : (S.vault.wsat S.masks.en S.dis ∗ₙ
        (S.masks.en E ∗ₙ
          (someOf fun j : Pos =>
            Connectives.pure (j ∈ nclose N) ∗ₙ S.vault.handle j c))) =
      ((S.vault.wsat S.masks.en S.dis ∗ₙ S.masks.en E) ∗ₙ
        (someOf fun j : Pos =>
          Connectives.pure (j ∈ nclose N) ∗ₙ S.vault.handle j c)) := by
    ac_rfl
  exact BI.entails_of_eq hEqOut

private theorem alloc_code (ok : S.Valid) (E : CoPset) (N : Namespace)
    (c : Formula U) :
    S.vault.denote c ⊢ₙ S.shift E E (S.vault.token N c) := by
  rw [shift_eq]
  apply BI.wand_intro
  unfold pool
  rw [wsat_eq S]
  have hEqIn : (S.vault.denote c ∗ₙ
        ((someOf (wsatAt S)) ∗ₙ S.masks.en E)) =
      (someOf (wsatAt S) ∗ₙ
        (S.vault.denote c ∗ₙ S.masks.en E)) := by ac_rfl
  refine Complete.trans (BI.entails_of_eq hEqIn) ?_
  apply BI.some_left_elim
  intro t
  let Ctx : Assertion R :=
    Connectives.pure (t.map Prod.fst).Nodup ∗ₙ
      (rows S t ∗ₙ (S.vault.denote c ∗ₙ S.masks.en E))
  have hEqT : (wsatAt S t ∗ₙ
        (S.vault.denote c ∗ₙ S.masks.en E)) =
      (S.vault.authority t ∗ₙ Ctx) := by
    unfold wsatAt Ctx
    ac_rfl
  refine Complete.trans (BI.entails_of_eq hEqT) ?_
  let Pfun : Pos → Assertion R := fun i =>
    Connectives.pure (i ∈ nclose N ∧ i ∉ t.map Prod.fst) ∗ₙ
      S.vault.authority ((i, c) :: t) ∗ₙ
        S.vault.handle i c ∗ₙ S.dis i
  have hExt : S.vault.authority t ⊢ₙ BasicUpdate.upd (someOf Pfun) :=
    ok.extend t N c
  have hFramed : S.vault.authority t ∗ₙ Ctx ⊢ₙ
      BasicUpdate.upd (someOf Pfun) ∗ₙ Ctx :=
    BI.sep_left hExt (R := Ctx)
  have hUpd : S.vault.authority t ∗ₙ Ctx ⊢ₙ
      BasicUpdate.upd ((someOf Pfun) ∗ₙ Ctx) :=
    Complete.trans hFramed (BasicUpdate.frame_right (P := someOf Pfun) (R := Ctx))
  have hInner : (someOf Pfun) ∗ₙ Ctx ⊢ₙ S.pool E ∗ₙ S.vault.token N c := by
    apply BI.some_left_elim
    intro i
    exact S.alloc_step (E := E) (N := N) (i := i) c t
  exact Complete.trans hUpd (BasicUpdate.mono hInner)

/-- Allocate with the body in hand and return a persistent handle. -/
theorem alloc (ok : S.Valid) (E : CoPset) (N : Namespace)
    (P : Assertion R) [S.vault.Rep P] :
    P ⊢ₙ S.shift E E (S.vault.inv N P) := by
  rename_i r
  cases r with
  | mk c hc =>
    conv =>
      lhs
      rw [← hc]
    change S.vault.denote c ⊢ₙ S.shift E E (S.vault.token N c)
    exact S.alloc_code ok E N c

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
