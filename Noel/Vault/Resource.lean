import Noel.Core.BI
import Jingle.Std.Namespaces
import Jingle.Std.GenSetsInstances

/-! The concrete resource for invariant storage, parameterized by user
resources and any interpreted code type. Invalid elements remain in the carrier to keep composition total.
Finite support is a validity condition. No decision procedure compares codes. -/
namespace Noel.Vault
open Jingle.Std Connectives
open scoped Noel.Logic
open BasicUpdate

section
variable {R C : Type} [RA R]

structure Enabled (R : Type) [RA R] where
  en : CoPset → Assertion R
  zero : en ∅ ⊣⊢ₙ emp
  combine : ∀ E F, en E ∗ₙ en F ⊣⊢ₙ Connectives.pure (E ## F) ∗ₙ en (E ∪ F)

/-- The invariant protocol observes only an interpretation and table operations. -/
structure Store (C R : Type) [RA R] where
  denote : C → Assertion R
  handle : Pos → C → Assertion R
  authority : List (Pos × C) → Assertion R
  masks : Enabled R
  dis : Pos → Assertion R

namespace Store
variable (S : Store C R)

def token (N : Namespace) (c : C) : Assertion R :=
  someOf fun i => Connectives.pure (i ∈ nclose N) ∗ₙ S.handle i c

/-- Laws required of the concrete storage algebra. These are obligations
for a provider, never implicit assumptions on arbitrary tokens. -/
structure Valid : Prop where
  handle_copy : ∀ i c, S.handle i c ⊢ₙ box (S.handle i c)
  lookup : ∀ t i c, S.authority t ∗ₙ S.handle i c ⊢ₙ Connectives.pure ((i,c) ∈ t)
  disable_once : ∀ i, S.dis i ∗ₙ S.dis i ⊢ₙ Connectives.pure False
  extend : ∀ t N c, S.authority t ⊢ₙ upd (
    someOf fun i => Connectives.pure (i ∈ nclose N ∧ i ∉ t.map Prod.fst) ∗ₙ
      S.authority ((i,c) :: t) ∗ₙ S.handle i c ∗ₙ S.dis i)

end Store
end

inductive Exclusive (X : Type) where
  | unit
  | one (x : X)
  | conflict

def Exclusive.merge {X : Type} : Exclusive X → Exclusive X → Exclusive X
  | .unit, x => x
  | x, .unit => x
  | _, _ => .conflict

/-- Graphs represent finite partial maps on valid resources. -/
abbrev Graph (K X : Type) := K → X → Prop

def Bounded {K : Type} (used : K → Prop) : Prop :=
  ∃ keys : List K, ∀ k, used k → k ∈ keys

def Agrees {K X : Type} (g : Graph K X) : Prop :=
  Bounded (fun k => ∃ x, g k x) ∧ ∀ k x y, g k x → g k y → x = y

@[ext] structure Res (U C : Type) where
  user : U
  table : Exclusive (Graph Pos C)
  handles : Graph Pos C
  enabled : Pos → Nat
  disabled : Pos → Nat

variable {U C : Type} [RA U]

def empty : Res U C where
  user := RA.unit
  table := .unit
  handles := fun _ _ => False
  enabled := fun _ => 0
  disabled := fun _ => 0

def join (a b : Res U C) : Res U C where
  user := RA.op a.user b.user
  table := a.table.merge b.table
  handles := fun i c => a.handles i c ∨ b.handles i c
  enabled := fun i => a.enabled i + b.enabled i
  disabled := fun i => a.disabled i + b.disabled i

def retain (r : Res U C) : Res U C :=
  { (empty : Res U C) with user := RA.core r.user, handles := r.handles }

def Valid (r : Res U C) : Prop :=
  RA.valid r.user ∧ Agrees r.handles ∧
  (∀ i, r.enabled i ≤ 1) ∧ (∀ i, r.disabled i ≤ 1) ∧
  Bounded (fun i => r.disabled i ≠ 0) ∧
  match r.table with
  | .unit => True
  | .conflict => False
  | .one t => Agrees t ∧ ∀ i c, r.handles i c → t i c

/-- All addresses are initially enabled. The table and
the set of disabled names are empty. The injection accepts arbitrary valid user data. -/
def start (u : U) : Res U C :=
  { (empty : Res U C) with table := .one (fun _ _ => False), user := u, enabled := fun _ => 1 }

theorem start_valid {u : U} (hu : RA.valid u) : Valid (start (C := C) u) := by
  simp [Valid, start, empty, Agrees, Bounded, hu]

theorem valid_of_join_left {a b : Res U C} (h : Valid (join a b)) : Valid a := by
  simp only [Valid] at h
  have hu : RA.valid a.user := by
    apply @RA.valid_left U _
    exact h.1
  have hl0 := h.2.1
  simp only [Agrees] at hl0
  have hl : Agrees a.handles := by
    refine ⟨?_, ?_⟩
    · obtain ⟨keys, hk⟩ := hl0.1
      exact ⟨keys, fun k ⟨x, hx⟩ => hk k ⟨x, Or.inl hx⟩⟩
    · intro k x y hx hy
      exact hl0.2 k x y (Or.inl hx) (Or.inl hy)
  have he : ∀ i, a.enabled i ≤ 1 := by
    intro i
    have v := h.2.2.1 i
    simp only [join] at v ⊢
    omega
  have hd : ∀ i, a.disabled i ≤ 1 := by
    intro i
    have v := h.2.2.2.1 i
    simp only [join] at v ⊢
    omega
  have hr : Bounded (fun i => a.disabled i ≠ 0) := by
    obtain ⟨keys, hk⟩ := h.2.2.2.2.1
    refine ⟨keys, fun i hi => hk i ?_⟩
    simp only [join] at hi ⊢
    omega
  have ht : match a.table with
      | Exclusive.unit => True
      | Exclusive.conflict => False
      | Exclusive.one t => Agrees t ∧ ∀ i c, a.handles i c → t i c := by
    have htFull := h.2.2.2.2.2
    simp only [join] at htFull
    cases hta : a.table with
    | unit => exact trivial
    | conflict =>
      cases htb : b.table <;> simp_all [Exclusive.merge]
    | one t =>
      cases htb : b.table with
      | unit =>
        simp only [Exclusive.merge, hta, htb] at htFull
        exact ⟨htFull.1, fun i c hc => htFull.2 i c (Or.inl hc)⟩
      | one u =>
        simp only [Exclusive.merge, hta, htb] at htFull
      | conflict =>
        simp only [Exclusive.merge, hta, htb] at htFull
  exact ⟨hu, hl, he, hd, hr, ht⟩

instance resource : RA (Res U C) where
  op := join
  unit := empty
  valid := Valid
  core := retain
  assoc := by
    intro a b c
    apply Res.ext <;> simp [join, RA.assoc, Nat.add_assoc, or_assoc]
    cases a.table <;> cases b.table <;> cases c.table <;> rfl
  comm := by
    intro a b
    apply Res.ext <;> simp [join, RA.comm, Nat.add_comm, or_comm]
    cases a.table <;> cases b.table <;> rfl
  unit_r := by
    intro a
    apply Res.ext <;> simp [join, empty, RA.unit_r]
    cases a.table <;> rfl
  unit_ok := by simp [Valid, empty, Agrees, Bounded, RA.unit_ok]
  valid_left := valid_of_join_left
  core_left := by
    intro a
    apply Res.ext <;> simp [join, retain, empty, RA.core_left, Exclusive.merge]
  core_idem := by
    intro a
    apply Res.ext <;> simp [retain, empty, RA.core_idem]
  core_mono := by
    intro a b
    obtain ⟨z, hz⟩ := RA.core_mono a.user b.user
    refine ⟨{ retain b with user := z }, ?_⟩
    apply Res.ext <;> simp [join, retain, empty, hz, Exclusive.merge]

private theorem valid_of_join_right {a b : Res U C} (h : Valid (join a b)) : Valid b := by
  have h' : Valid (RA.op a b) := h
  rw [RA.comm a b] at h'
  exact valid_of_join_left h'

def maskRes (U : Type) [RA U] (E : CoPset) : Res U C :=
  { (empty : Res U C) with enabled := fun i => if CoPsetRaw.ElemOf i E.tree then 1 else 0 }

theorem op_perm4 (a b f g : Res U C) :
    RA.op (RA.op a b) (RA.op f g) = RA.op (RA.op a f) (RA.op b g) := by
  rw [RA.assoc, RA.assoc]
  congr 1
  rw [← RA.assoc, RA.comm b f, RA.assoc]

theorem own_sep {a b : Res U C} (ha : RA.valid a) (hb : RA.valid b) :
    @Connectives.sep (Assertion (Res U C)) _ (Assertion.own a) (Assertion.own b) =
      Assertion.own (RA.op a b) := by
  apply Complete.antisymm
  · rintro r ⟨x, y, hr, hx, hy⟩
    obtain ⟨f, hf⟩ := hx
    obtain ⟨g, hg⟩ := hy
    obtain ⟨k, hk⟩ := hr
    refine ⟨RA.op (RA.op f g) k, ?_⟩
    change RA.op (RA.op a b) (RA.op (RA.op f g) k) = r.val
    rw [← hk, ← hf, ← hg]
    rw [← RA.assoc]
    rw [op_perm4]
  · intro r hr
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hr, extends_refl a, extends_refl b⟩

theorem mask_valid (E : CoPset) : Valid (maskRes (C := C) U E) := by
  simp only [Valid, maskRes, empty, Agrees, Bounded]
  refine ⟨RA.unit_ok, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨[], ?_⟩, ?_⟩
    · intro k hk
      rcases hk with ⟨x, hx⟩
      exact hx.elim
    · intro k x y hx
      exact hx.elim
  · intro i
    split <;> omega
  · intro i
    omega
  · exact ⟨[], by intro i hi; simp at hi⟩
  · trivial

theorem mask_join_eq {E F : CoPset} (h : E ## F) :
    join (maskRes (C := C) U E) (maskRes (C := C) U F) = maskRes (C := C) U (E ∪ F) := by
  apply Res.ext
  · change RA.op RA.unit RA.unit = RA.unit
    exact RA.unit_r RA.unit
  · simp [join, maskRes, empty, Exclusive.merge]
  · funext i c; simp [join, maskRes, empty]
  · funext i
    by_cases hE : i ∈ E <;> by_cases hF : i ∈ F
    · exact (h i ⟨hE, hF⟩).elim
    · have hU : i ∈ E ∪ F := CoPset.in_union.mpr (Or.inl hE)
      have hEb : CoPsetRaw.ElemOf i E.tree = true := hE
      have hFb : CoPsetRaw.ElemOf i F.tree = false := Bool.eq_false_iff.mpr hF
      have hUb : CoPsetRaw.ElemOf i (E ∪ F).tree = true := hU
      simp [join, maskRes, empty, hEb, hFb, hUb]
    · have hU : i ∈ E ∪ F := CoPset.in_union.mpr (Or.inr hF)
      have hEb : CoPsetRaw.ElemOf i E.tree = false := Bool.eq_false_iff.mpr hE
      have hFb : CoPsetRaw.ElemOf i F.tree = true := hF
      have hUb : CoPsetRaw.ElemOf i (E ∪ F).tree = true := hU
      simp [join, maskRes, empty, hEb, hFb, hUb]
    · have hU : i ∉ E ∪ F := by
        rw [CoPset.in_union]
        exact not_or.mpr ⟨hE, hF⟩
      have hEb : CoPsetRaw.ElemOf i E.tree = false := Bool.eq_false_iff.mpr hE
      have hFb : CoPsetRaw.ElemOf i F.tree = false := Bool.eq_false_iff.mpr hF
      have hUb : CoPsetRaw.ElemOf i (E ∪ F).tree = false := Bool.eq_false_iff.mpr hU
      simp [join, maskRes, empty, hEb, hFb, hUb]
  · funext i; simp [join, maskRes, empty]

def masks (U : Type) [RA U] : Enabled (Res U C) where
  en E := Assertion.own (maskRes (C := C) U E)
  zero := by
    constructor
    · intro r hr
      trivial
    · intro r hr
      change Extends (maskRes (C := C) U ∅) r.val
      have hm : maskRes (C := C) U ∅ = empty := by
        apply Res.ext
        · rfl
        · simp [maskRes, empty]
        · funext i c; simp [maskRes, empty]
        · funext i; cases i <;> rfl
        · funext i; rfl
      rw [hm]
      exact ⟨r.val, (RA.comm RA.unit r.val).trans (RA.unit_r r.val)⟩
  combine := by
    intro E F
    change Assertion.own (maskRes (C := C) U E) ∗ₙ Assertion.own (maskRes (C := C) U F) ⊣⊢ₙ
      Connectives.pure (E ## F) ∗ₙ Assertion.own (maskRes (C := C) U (E ∪ F))
    rw [own_sep (mask_valid E) (mask_valid F)]
    constructor
    · intro r hr
      obtain ⟨f, hf⟩ := hr
      have hv : Valid r.val := r.property
      simp only [Valid] at hv
      have hdisj : E ## F := by
        intro i hi
        have hle : r.val.enabled i ≤ 1 := hv.2.2.1 i
        have he : r.val.enabled i =
            (join (maskRes (C := C) U E) (maskRes (C := C) U F)).enabled i + f.enabled i := by
          rw [← hf]
          rfl
        have hiEb : CoPsetRaw.ElemOf i E.tree = true := hi.1
        have hiFb : CoPsetRaw.ElemOf i F.tree = true := hi.2
        simp [join, maskRes, empty, hiEb, hiFb] at he
        omega
      have hjoin := mask_join_eq (C := C) (U := U) hdisj
      have hown : Extends (maskRes (C := C) U (E ∪ F)) r.val := by
        rw [← hjoin]
        exact ⟨f, hf⟩
      exact ⟨⟨RA.unit, RA.unit_ok⟩, r, by
        simpa [RA.comm, RA.unit_r] using extends_refl r.val, hdisj, hown⟩
    · rintro r ⟨a, b, hab, hp, hown⟩
      have hdisj : E ## F := hp
      have hjoin := mask_join_eq (C := C) (U := U) hdisj
      have hb : Extends (join (maskRes (C := C) U E) (maskRes (C := C) U F)) b.val := by
        rw [hjoin]
        exact hown
      have hba : Extends b.val (RA.op a.val b.val) := by
        refine ⟨a.val, ?_⟩
        rw [RA.comm]
      exact extends_trans hb (extends_trans hba hab)

@[instance_reducible] def store (read : C → Assertion (Res U C)) : Store C (Res U C) where
  denote := read
  handle i c := Assertion.own { (empty : Res U C) with handles := fun j d => j = i ∧ d = c }
  authority t := Assertion.own { (empty : Res U C) with table := .one (fun i c => (i, c) ∈ t) }
  masks := masks U
  dis i := Assertion.own { (empty : Res U C) with disabled := fun j => if i = j then 1 else 0 }

abbrev handleRes (i : Pos) (c : C) : Res U C :=
  { (empty : Res U C) with handles := fun j d => j = i ∧ d = c }

abbrev disRes (i : Pos) : Res U C :=
  { (empty : Res U C) with disabled := fun j => if i = j then 1 else 0 }

abbrev authorityRes (t : List (Pos × C)) : Res U C :=
  { (empty : Res U C) with table := .one (fun i c => (i, c) ∈ t) }

theorem core_unit : RA.core (RA.unit : U) = RA.unit := by
  calc RA.core RA.unit = RA.op (RA.core RA.unit) RA.unit := (RA.unit_r _).symm
    _ = RA.unit := RA.core_left RA.unit

theorem core_standard (h : Graph Pos C) :
    RA.core ({ (empty : Res U C) with handles := h } : Res U C) =
      { (empty : Res U C) with handles := h } := by
  apply Res.ext
  · change RA.core (RA.unit : U) = RA.unit
    exact core_unit
  · rfl
  · rfl
  · rfl
  · rfl

theorem own_box {a : Res U C} (hcore : RA.core a = a) :
    Assertion.own a ⊢ₙ box (Assertion.own a) := by
  intro r hr
  constructor
  · trivial
  · change Extends a (RA.core r.val)
    obtain ⟨f, hf⟩ := hr
    obtain ⟨z, hz⟩ := RA.core_mono a f
    refine ⟨z, ?_⟩
    rw [← hcore]
    exact hz.trans (by rw [hf])

omit [RA U] in
theorem agrees_empty {K X : Type} :
    Agrees (fun (_ : K) (_ : X) => False) := by
  constructor
  · refine ⟨[], ?_⟩
    rintro k ⟨x, hx⟩
    exact hx.elim
  · intro k x y hx
    exact hx.elim

theorem agrees_handle_single (i : Pos) (c : C) :
    Agrees (fun (j : Pos) (d : C) => j = i ∧ d = c) := by
  constructor
  · refine ⟨[i], ?_⟩
    rintro j ⟨d, rfl, rfl⟩
    simp
  · intro j x y hx hy
    exact hx.2.trans hy.2.symm

theorem valid_handle_single (i : Pos) (c : C) :
    Valid (handleRes (U := U) i c) := by
  simp only [Valid, empty]
  refine ⟨RA.unit_ok, agrees_handle_single i c, ?_, ?_, ?_, ?_⟩
  · intro j; omega
  · intro j; omega
  · exact ⟨[], by intro j hj; simp at hj⟩
  · trivial

theorem valid_dis_single (i : Pos) : Valid (disRes (C := C) (U := U) i) := by
  simp only [Valid, empty]
  refine ⟨RA.unit_ok, agrees_empty, ?_, ?_, ?_, ?_⟩
  · intro j; omega
  · intro j; by_cases h : i = j <;> simp [h]
  · refine ⟨[i], ?_⟩
    intro j hj
    by_cases h : i = j
    · simp [h]
    · simp [h] at hj
  · trivial

theorem authority_valid_of_agrees {t : List (Pos × C)}
    (ht : Agrees (fun j c => (j, c) ∈ t)) :
    Valid (authorityRes (U := U) t) := by
  simp only [Valid, empty]
  refine ⟨RA.unit_ok, agrees_empty, ?_, ?_, ?_, ?_⟩
  · intro j; omega
  · intro j; omega
  · exact ⟨[], by intro j hj; simp at hj⟩
  · exact ⟨ht, fun j c h => h.elim⟩

theorem table_of_authority_extends {t : List (Pos × C)} {r : Res U C}
    (hr : Extends (authorityRes (U := U) t) r) (hv : Valid r) :
    r.table = .one (fun j c => (j, c) ∈ t) := by
  obtain ⟨rf, hrf⟩ := hr
  have hjoin : join (authorityRes (U := U) t) rf = r := hrf
  rw [← hjoin]
  cases htab : rf.table with
  | unit =>
    simp [join, empty, htab, Exclusive.merge]
  | one x =>
    exfalso
    have hvalid : Valid (join (authorityRes (U := U) t) rf) := by
      rw [hjoin]
      exact hv
    simp only [Valid, Agrees, join, empty, htab, Exclusive.merge] at hvalid
    exact hvalid.2.2.2.2.2.elim
  | conflict =>
    exfalso
    have hvalid : Valid (join (authorityRes (U := U) t) rf) := by
      rw [hjoin]
      exact hv
    simp only [Valid, Agrees, join, empty, htab, Exclusive.merge] at hvalid
    exact hvalid.2.2.2.2.2.elim

theorem frame_table_unit {r f : Res U C} {t : List (Pos × C)}
    (hrt : r.table = .one (fun j c => (j, c) ∈ t)) (hfv : Valid (join r f)) :
    f.table = Exclusive.unit := by
  cases hft : f.table with
  | unit => rfl
  | one x =>
    exfalso
    have hv := hfv
    simp only [Valid, Agrees, join, hrt, hft, Exclusive.merge] at hv
    exact hv.2.2.2.2.2.elim
  | conflict =>
    exfalso
    have hv := hfv
    simp only [Valid, Agrees, join, hrt, hft, Exclusive.merge] at hv
    exact hv.2.2.2.2.2.elim

omit [RA U] in
theorem agrees_cons_graph {t : List (Pos × C)} {i : Pos} {c : C}
    (ht : Agrees (fun (j : Pos) (d : C) => (j, d) ∈ t))
    (hi : i ∉ t.map Prod.fst) :
    Agrees (fun (j : Pos) (d : C) => (j, d) = (i, c) ∨ (j, d) ∈ t) := by
  constructor
  · rcases ht.1 with ⟨keys, hkeys⟩
    refine ⟨i :: keys, ?_⟩
    rintro j ⟨d, hnew | hold⟩
    · rw [List.mem_cons]
      left
      exact congrArg Prod.fst hnew
    · exact List.mem_cons_of_mem i (hkeys j ⟨d, hold⟩)
  · intro j d1 d2 h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact congrArg Prod.snd (h1.trans h2.symm)
    · exfalso
      apply hi
      exact List.mem_map.mpr ⟨(j, d2), h2, congrArg Prod.fst h1⟩
    · exfalso
      apply hi
      exact List.mem_map.mpr ⟨(j, d1), h1, congrArg Prod.fst h2⟩
    · exact ht.2 j d1 d2 h1 h2

theorem store_valid (read : C → Assertion (Res U C)) : (store read).Valid where
  handle_copy := by
    intro i c
    change Assertion.own (handleRes (U := U) i c) ⊢ₙ
      box (Assertion.own (handleRes (U := U) i c))
    apply own_box
    exact core_standard (fun j d => j = i ∧ d = c)
  lookup := by
    intro t i c
    change Assertion.own (authorityRes (U := U) t) ∗ₙ
        Assertion.own (handleRes (U := U) i c) ⊢ₙ Connectives.pure ((i, c) ∈ t)
    intro r hr
    obtain ⟨x, y, hxy, hx, hy⟩ := hr
    obtain ⟨fx, hfx⟩ := hx
    obtain ⟨fy, hfy⟩ := hy
    obtain ⟨fr, hfr⟩ := hxy
    let F : Res U C := RA.op (RA.op fx fy) fr
    have hEq : RA.op (RA.op (authorityRes (U := U) t) (handleRes i c)) F = r.val := by
      change RA.op (RA.op (authorityRes (U := U) t) (handleRes i c))
        (RA.op (RA.op fx fy) fr) = r.val
      rw [← RA.assoc]
      rw [op_perm4 (authorityRes (U := U) t) (handleRes (U := U) i c) fx fy]
      rw [RA.assoc]
      rw [hfx, hfy]
      rw [← RA.assoc]
      exact hfr
    have hvprod : RA.valid (RA.op (RA.op (authorityRes (U := U) t) (handleRes i c)) F) := by
      rw [hEq]
      exact r.property
    have hv : RA.valid (RA.op (authorityRes (U := U) t) (handleRes i c)) :=
      @RA.valid_left (Res U C) _ _ F hvprod
    change Valid (RA.op (authorityRes (U := U) t) (handleRes i c)) at hv
    change Valid (join (authorityRes (U := U) t) (handleRes i c)) at hv
    simp only [Valid, join, empty, Exclusive.merge, Agrees] at hv
    exact hv.2.2.2.2.2.2 i c (Or.inr ⟨rfl, rfl⟩)
  disable_once := by
    intro i
    change Assertion.own (disRes (C := C) (U := U) i) ∗ₙ
        Assertion.own (disRes (C := C) (U := U) i) ⊢ₙ Connectives.pure False
    rw [own_sep (valid_dis_single i) (valid_dis_single i)]
    intro r hr
    obtain ⟨f, hf⟩ := hr
    have hrv : RA.valid (RA.op (RA.op (disRes (C := C) (U := U) i) (disRes i)) f) := by
      rw [hf]
      exact r.property
    have hv : RA.valid (RA.op (disRes (C := C) (U := U) i) (disRes i)) :=
      @RA.valid_left (Res U C) _ (RA.op (disRes (C := C) (U := U) i) (disRes i)) f hrv
    change Valid (RA.op (disRes (C := C) (U := U) i) (disRes i)) at hv
    simp only [Valid] at hv
    have hle := hv.2.2.2.1 i
    have he : (RA.op (disRes (C := C) (U := U) i) (disRes i)).disabled i = 2 := by
      change (join (disRes (C := C) (U := U) i) (disRes i)).disabled i = 2
      simp [join, empty]
    rw [he] at hle
    omega
  extend := by
    intro t N c
    let Pfun : Pos → Assertion (Res U C) := fun i =>
      Connectives.pure (i ∈ nclose N ∧ i ∉ t.map Prod.fst) ∗ₙ
        (Assertion.own (authorityRes (U := U) ((i, c) :: t)) ∗ₙ
          (Assertion.own (handleRes (U := U) i c) ∗ₙ
            Assertion.own (disRes (C := C) (U := U) i)))
    change Assertion.own (authorityRes (U := U) t) ⊢ₙ
      BasicUpdate.upd (someOf Pfun)
    intro r hr
    unfold BasicUpdate.upd Assertion.basic Assertion.update
    change ∃ a : Good (Res U C), Extends a.val r.val ∧
      (∀ f : Res U C, RA.valid (RA.op a.val f) →
        ∃ s : Good (Res U C), RA.valid (RA.op s.val f) ∧ (someOf Pfun).holds s)
    refine ⟨r, extends_refl r.val, ?_⟩
    intro f hfvalid
    have hfvalid' : Valid (join r.val f) := hfvalid
    have hr_table : r.val.table = .one (fun j d => (j, d) ∈ t) :=
      table_of_authority_extends hr r.property
    obtain ⟨rf, hrf⟩ := hr
    have hrf_eq : join (authorityRes (U := U) t) rf = r.val := hrf
    have hrv : Valid (join (authorityRes (U := U) t) rf) := by
      rw [hrf_eq]
      exact r.property
    have hauth_valid : Valid (authorityRes (U := U) t) :=
      @RA.valid_left (Res U C) _ _ rf hrv
    have htAgree : Agrees (fun (j : Pos) (d : C) => (j, d) ∈ t) := by
      have hv := hauth_valid
      simp only [Valid, empty] at hv
      exact hv.2.2.2.2.2.1
    have hf : Valid f := valid_of_join_right hfvalid'
    have hf' := hf
    simp only [Valid, Agrees] at hf'
    obtain ⟨hfu, ⟨hBHand, hUHand⟩, hfen, hfdis, hfbdis, hftab⟩ := hf'
    obtain ⟨hkeysH, hkeyH⟩ := hBHand
    obtain ⟨keysD, hkeyD⟩ := hfbdis
    let forbidden : Std.ExtTreeSet Pos :=
      Jingle.Std.LawfulSet.ofList (t.map Prod.fst ++ keysD)
    obtain ⟨i, hiF, hiN⟩ := fresh_name forbidden N
    have hiT : i ∉ t.map Prod.fst := by
      intro hmem
      apply hiF
      change i ∈ Jingle.Std.LawfulSet.ofList (t.map Prod.fst ++ keysD)
      exact (Jingle.Std.LawfulSet.mem_ofList (S := Std.ExtTreeSet Pos) (A := Pos)).mp
        (List.mem_append.mpr (Or.inl hmem))
    have hiD : f.disabled i = 0 := by
      by_cases hzero : f.disabled i = 0
      · exact hzero
      · exfalso
        apply hiF
        change i ∈ Jingle.Std.LawfulSet.ofList (t.map Prod.fst ++ keysD)
        exact (Jingle.Std.LawfulSet.mem_ofList (S := Std.ExtTreeSet Pos) (A := Pos)).mp
          (List.mem_append.mpr (Or.inr (hkeyD i hzero)))
    have hftUnit : f.table = .unit := frame_table_unit hr_table hfvalid'
    have hgAgree : Agrees (fun (j : Pos) (d : C) => (j, d) ∈ ((i, c) :: t)) := by
      have hc := agrees_cons_graph (c := c) htAgree hiT
      simpa only [List.mem_cons] using hc
    have hfHandlesT : ∀ (j : Pos) (d : C), f.handles j d → (j, d) ∈ t := by
      have hv := hfvalid'
      simp only [Valid, Agrees, join, hr_table, hftUnit, Exclusive.merge] at hv
      exact fun j d hd => hv.2.2.2.2.2.2 j d (Or.inr hd)
    let sval : Res U C := join (authorityRes (U := U) ((i, c) :: t))
      (join (handleRes (U := U) i c) (disRes (C := C) (U := U) i))
    have hsvalid : Valid (join sval f) := by
      simp only [Valid, Agrees, sval, join, empty,
        false_or, or_false, Nat.zero_add, Exclusive.merge, hftUnit]
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · have huser : RA.op (RA.op RA.unit (RA.op RA.unit RA.unit)) f.user = f.user := by
          rw [RA.unit_r RA.unit, RA.unit_r RA.unit, RA.comm RA.unit f.user, RA.unit_r]
        rw [huser]
        exact hfu
      · refine ⟨i :: hkeysH, ?_⟩
        rintro k ⟨x, hnew | hfhandles⟩
        · exact List.mem_cons.mpr (Or.inl hnew.1)
        · exact List.mem_cons_of_mem i (hkeyH k ⟨x, hfhandles⟩)
      · intro k x y hx hy
        rcases hx with ⟨hkx, hxc⟩ | hx <;> rcases hy with ⟨hky, hyc⟩ | hy
        · exact hxc.trans hyc.symm
        · subst k
          have hmem := hfHandlesT i y hy
          exact (hiT (List.mem_map.mpr ⟨(i, y), hmem, rfl⟩)).elim
        · subst k
          have hmem := hfHandlesT i x hx
          exact (hiT (List.mem_map.mpr ⟨(i, x), hmem, rfl⟩)).elim
        · exact hUHand k x y hx hy
      · intro j
        simpa only [Nat.zero_add] using hfen j
      · intro j
        by_cases h : i = j
        · subst j
          simp [hiD]
        · have hif : (if i = j then 1 else 0) = 0 := by simp [h]
          rw [hif]
          have hd := hfdis j
          omega
      · refine ⟨i :: keysD, ?_⟩
        intro j hj
        rw [List.mem_cons]
        by_cases h : i = j
        · exact Or.inl h.symm
        · by_cases hz : f.disabled j = 0
          · exfalso
            apply hj
            simp [h, hz]
          · exact Or.inr (hkeyD j hz)
      · refine ⟨hgAgree, ?_⟩
        intro j d hd
        rw [List.mem_cons]
        rcases hd with ⟨hj, hd⟩ | hd
        · exact Or.inl (Prod.ext hj hd)
        · exact Or.inr (hfHandlesT j d hd)
    have hsvalValid : Valid sval := by
      have hrv : Valid (RA.op sval f) := hsvalid
      exact @RA.valid_left (Res U C) _ sval f hrv
    let sout : Good (Res U C) := ⟨sval, hsvalValid⟩
    have hsoutF : Valid (RA.op sout.val f) := hsvalid
    have hsoutP : (someOf Pfun).holds sout := by
      change ∃ p : Assertion (Res U C), (∃ k, Pfun k = p) ∧ p.holds sout
      refine ⟨Pfun i, ⟨i, rfl⟩, ?_⟩
      change ∃ a b : Good (Res U C), Extends (RA.op a.val b.val) sout.val ∧
        (Connectives.pure (i ∈ nclose N ∧ i ∉ t.map Prod.fst) : Assertion (Res U C)).holds a ∧
        (Assertion.own (authorityRes (U := U) ((i, c) :: t)) ∗ₙ
          (Assertion.own (handleRes (U := U) i c) ∗ₙ
            Assertion.own (disRes (C := C) (U := U) i))).holds b
      refine ⟨⟨RA.unit, RA.unit_ok⟩, sout, ?_, ⟨hiN, hiT⟩, ?_⟩
      · refine ⟨RA.unit, ?_⟩
        rw [RA.comm RA.unit sval, RA.unit_r, RA.unit_r]
      · have hauthNewValid : Valid (authorityRes (U := U) ((i, c) :: t)) :=
          authority_valid_of_agrees hgAgree
        have hhdValid : Valid (join (handleRes (U := U) i c) (disRes (C := C) (U := U) i)) :=
          valid_of_join_right hsvalValid
        refine ⟨⟨authorityRes (U := U) ((i, c) :: t), hauthNewValid⟩,
          ⟨join (handleRes (U := U) i c) (disRes (C := C) (U := U) i), hhdValid⟩, ?_,
          extends_refl _, ?_⟩
        · exact extends_refl _
        · refine ⟨⟨handleRes (U := U) i c, valid_handle_single i c⟩,
            ⟨disRes (C := C) (U := U) i, valid_dis_single i⟩, ?_, extends_refl _, extends_refl _⟩
          exact extends_refl _
    exact ⟨sout, hsoutF, hsoutP⟩

end Noel.Vault
