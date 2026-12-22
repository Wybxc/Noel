import Noel.Core.BI
import Noel.Vault.Representation

/-! The concrete resource for invariant storage, parameterized by user
resources. Invalid elements remain in the carrier to keep composition total.
Finite support is a validity condition. No decision procedure compares codes. -/
namespace Noel.Vault
open Iris.Std Connectives
open scoped Noel.Logic
open BasicUpdate

section
variable {R U : Type} [RA R]

structure Enabled (R : Type) [RA R] where
  en : CoPset → Assertion R
  zero : en ∅ ⊣⊢ₙ emp
  combine : ∀ E F, en E ∗ₙ en F ⊣⊢ₙ Connectives.pure (E ## F) ∗ₙ en (E ∪ F)

structure Store (U R : Type) [RA R] where
  vault : Vault U (Assertion R)
  masks : Enabled R
  dis : Pos → Assertion R

namespace Store
variable (S : Store U R)

/-- Laws required of the concrete storage algebra. These are obligations
for a provider, never implicit assumptions on arbitrary tokens. -/
structure Valid : Prop where
  handle_copy : ∀ i c, S.vault.handle i c ⊢ₙ box (S.vault.handle i c)
  saved_copy : ∀ n c, S.vault.saved n c ⊢ₙ box (S.vault.saved n c)
  saved_agree : ∀ n c d, S.vault.saved n c ∗ₙ S.vault.saved n d ⊢ₙ Connectives.pure (c = d)
  saved_alloc : ∀ c, emp ⊢ₙ upd (someOf fun n => S.vault.saved n c)
  lookup : ∀ t i c, S.vault.authority t ∗ₙ S.vault.handle i c ⊢ₙ Connectives.pure ((i,c) ∈ t)
  disable_once : ∀ i, S.dis i ∗ₙ S.dis i ⊢ₙ Connectives.pure False
  extend : ∀ t N c, S.vault.authority t ⊢ₙ upd (
    someOf fun i => Connectives.pure (i ∈ nclose N ∧ i ∉ t.map Prod.fst) ∗ₙ
      S.vault.authority ((i,c) :: t) ∗ₙ S.vault.handle i c ∗ₙ S.dis i)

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

@[ext] structure Res (U : Type) where
  user : U
  table : Exclusive (Graph Pos (Formula U))
  handles : Graph Pos (Formula U)
  saved : Graph Nat (Nat → Formula U)
  enabled : Pos → Nat
  disabled : Pos → Nat

variable {U : Type} [RA U]

def empty : Res U where
  user := RA.unit
  table := .unit
  handles := fun _ _ => False
  saved := fun _ _ => False
  enabled := fun _ => 0
  disabled := fun _ => 0

def join (a b : Res U) : Res U where
  user := RA.op a.user b.user
  table := a.table.merge b.table
  handles := fun i c => a.handles i c ∨ b.handles i c
  saved := fun n c => a.saved n c ∨ b.saved n c
  enabled := fun i => a.enabled i + b.enabled i
  disabled := fun i => a.disabled i + b.disabled i

def retain (r : Res U) : Res U :=
  { empty with user := RA.core r.user, handles := r.handles, saved := r.saved }

def Valid (r : Res U) : Prop :=
  RA.valid r.user ∧ Agrees r.handles ∧ Agrees r.saved ∧
  (∀ i, r.enabled i ≤ 1) ∧ (∀ i, r.disabled i ≤ 1) ∧
  Bounded (fun i => r.disabled i ≠ 0) ∧
  match r.table with
  | .unit => True
  | .conflict => False
  | .one t => Agrees t ∧ ∀ i c, r.handles i c → t i c

/-- All addresses are initially enabled. No handle, disabled name or
saved family is allocated. The injection accepts arbitrary valid user data. -/
def start (u : U) : Res U :=
  { empty with table := .one (fun _ _ => False), user := u, enabled := fun _ => 1 }

theorem start_valid {u : U} (hu : RA.valid u) : Valid (start u) := by
  simp [Valid, start, empty, Agrees, Bounded, hu]

instance resource : RA (Res U) where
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
  valid_left := by
    intro a b h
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
    have hs0 := h.2.2.1
    simp only [Agrees] at hs0
    have hs : Agrees a.saved := by
      refine ⟨?_, ?_⟩
      · obtain ⟨keys, hk⟩ := hs0.1
        exact ⟨keys, fun k ⟨x, hx⟩ => hk k ⟨x, Or.inl hx⟩⟩
      · intro k x y hx hy
        exact hs0.2 k x y (Or.inl hx) (Or.inl hy)
    have he : ∀ i, a.enabled i ≤ 1 := by
      intro i
      have v := h.2.2.2.1 i
      simp only [join] at v ⊢
      omega
    have hd : ∀ i, a.disabled i ≤ 1 := by
      intro i
      have v := h.2.2.2.2.1 i
      simp only [join] at v ⊢
      omega
    have hr : Bounded (fun i => a.disabled i ≠ 0) := by
      obtain ⟨keys, hk⟩ := h.2.2.2.2.2.1
      refine ⟨keys, fun i hi => hk i ?_⟩
      simp only [join] at hi ⊢
      omega
    have ht : match a.table with
        | Exclusive.unit => True
        | Exclusive.conflict => False
        | Exclusive.one t => Agrees t ∧ ∀ i c, a.handles i c → t i c := by
      have htFull := h.2.2.2.2.2.2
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
    exact ⟨hu, hl, hs, he, hd, hr, ht⟩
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

def vault (U : Type) [RA U] : Vault U (Assertion (Res U)) where
  own u := Assertion.own { empty with user := u }
  handle i c := Assertion.own { empty with handles := fun j d => j = i ∧ d = c }
  saved n c := Assertion.own { empty with saved := fun m d => m = n ∧ d = c }
  authority t := Assertion.own { empty with table := .one (fun i c => (i, c) ∈ t) }

private def maskRes (U : Type) [RA U] (E : CoPset) : Res U :=
  { empty with enabled := fun i => if CoPsetRaw.ElemOf i E.tree then 1 else 0 }

private theorem op_perm4 (a b f g : Res U) :
    RA.op (RA.op a b) (RA.op f g) = RA.op (RA.op a f) (RA.op b g) := by
  rw [RA.assoc, RA.assoc]
  congr 1
  rw [← RA.assoc, RA.comm b f, RA.assoc]

private theorem own_sep {a b : Res U} (ha : RA.valid a) (hb : RA.valid b) :
    @Connectives.sep (Assertion (Res U)) _ (Assertion.own a) (Assertion.own b) =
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

private theorem mask_valid (E : CoPset) : Valid (maskRes U E) := by
  simp only [Valid, maskRes, empty, Agrees, Bounded]
  refine ⟨RA.unit_ok, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨[], ?_⟩, ?_⟩
    · intro k hk
      rcases hk with ⟨x, hx⟩
      exact hx.elim
    · intro k x y hx
      exact hx.elim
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

private theorem mask_join_eq {E F : CoPset} (h : E ## F) :
    join (maskRes U E) (maskRes U F) = maskRes U (E ∪ F) := by
  apply Res.ext
  · change RA.op RA.unit RA.unit = RA.unit
    exact RA.unit_r RA.unit
  · simp [join, maskRes, empty, Exclusive.merge]
  · funext i c; simp [join, maskRes, empty]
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

def masks (U : Type) [RA U] : Enabled (Res U) where
  en E := Assertion.own (maskRes U E)
  zero := by
    constructor
    · intro r hr
      trivial
    · intro r hr
      change Extends (maskRes U ∅) r.val
      have hm : maskRes U ∅ = empty := by
        apply Res.ext
        · rfl
        · simp [maskRes, empty]
        · funext i c; simp [maskRes, empty]
        · funext i c; simp [maskRes, empty]
        · funext i; cases i <;> rfl
        · funext i; rfl
      rw [hm]
      exact ⟨r.val, (RA.comm RA.unit r.val).trans (RA.unit_r r.val)⟩
  combine := by
    intro E F
    change Assertion.own (maskRes U E) ∗ₙ Assertion.own (maskRes U F) ⊣⊢ₙ
      Connectives.pure (E ## F) ∗ₙ Assertion.own (maskRes U (E ∪ F))
    rw [own_sep (mask_valid E) (mask_valid F)]
    constructor
    · intro r hr
      obtain ⟨f, hf⟩ := hr
      have hv : Valid r.val := r.property
      simp only [Valid] at hv
      have hdisj : E ## F := by
        intro i hi
        have hle : r.val.enabled i ≤ 1 := hv.2.2.2.1 i
        have he : r.val.enabled i =
            (join (maskRes U E) (maskRes U F)).enabled i + f.enabled i := by
          rw [← hf]
          rfl
        have hiEb : CoPsetRaw.ElemOf i E.tree = true := hi.1
        have hiFb : CoPsetRaw.ElemOf i F.tree = true := hi.2
        simp [join, maskRes, empty, hiEb, hiFb] at he
        omega
      have hjoin := mask_join_eq (U := U) hdisj
      have hown : Extends (maskRes U (E ∪ F)) r.val := by
        rw [← hjoin]
        exact ⟨f, hf⟩
      exact ⟨⟨RA.unit, RA.unit_ok⟩, r, by
        simpa [RA.comm, RA.unit_r] using extends_refl r.val, hdisj, hown⟩
    · rintro r ⟨a, b, hab, hp, hown⟩
      have hdisj : E ## F := hp
      have hjoin := mask_join_eq (U := U) hdisj
      have hb : Extends (join (maskRes U E) (maskRes U F)) b.val := by
        rw [hjoin]
        exact hown
      have hba : Extends b.val (RA.op a.val b.val) := by
        refine ⟨a.val, ?_⟩
        rw [RA.comm]
      exact extends_trans hb (extends_trans hba hab)

def store (U : Type) [RA U] : Store U (Res U) where
  vault := vault U
  masks := masks U
  dis i := Assertion.own { empty with disabled := fun j => if i = j then 1 else 0 }

theorem store_valid (U : Type) [RA U] : (store U).Valid where
  handle_copy := by sorry -- GAP C4
  saved_copy := by sorry -- GAP C5
  saved_agree := by sorry -- GAP C6
  saved_alloc := by sorry -- GAP C7
  lookup := by sorry -- GAP C8
  disable_once := by sorry -- GAP C9
  extend := by sorry -- GAP C10

end Noel.Vault
