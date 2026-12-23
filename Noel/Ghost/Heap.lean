import Noel.Ghost.Ownership
import Init.Data.Rat.Lemmas

/-! A named, finite heap with fractional ownership. No language, program
step or WP is needed to specify the frame-preserving changes. -/
namespace Noel.Ghost.Heap
open RA Vault

/-- Extensional maps. Finiteness ensures the existence of fresh addresses
when locations are natural numbers. -/
@[ext] structure Map (L V : Type) where
  lookup : L → Option V
  finite : Bounded (fun l => lookup l ≠ none)

namespace Map
variable {L V : Type}

def empty : Map L V := ⟨fun _ => none, [], fun _ h => False.elim (h rfl)⟩

@[simp] theorem lookup_empty (l : L) : (empty : Map L V).lookup l = none := rfl

theorem fresh (h : Map Nat V) : ∃ l, h.lookup l = none := by
  obtain ⟨ls, inside⟩ := h.finite
  have bound (xs : List Nat) : ∃ n, ∀ i ∈ xs, i < n := by
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons a xs ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨a + n + 1, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · have := hn i hi
        omega
  obtain ⟨l, hl⟩ := bound ls
  exact ⟨l, Classical.byContradiction fun ne => Nat.lt_irrefl l (hl l (inside l ne))⟩

variable [DecidableEq L] (h : Map L V) (l : L) (x : Option V)

def set : Map L V where
  lookup k := if k = l then x else h.lookup k
  finite := by
    obtain ⟨ls, inside⟩ := h.finite
    refine ⟨l :: ls, fun k hk => List.mem_cons.mpr ?_⟩
    by_cases e : k = l
    · exact .inl e
    · exact .inr (inside k (by simpa [e] using hk))

@[simp] theorem lookup_set : (h.set l x).lookup l = x := by simp [set]

@[simp] theorem lookup_set_ne {k : L} (ne : k ≠ l) :
    (h.set l x).lookup k = h.lookup k := by simp [set, ne]

theorem set_same (hx : h.lookup l = x) : h.set l x = h := by
  apply Map.ext
  funext k
  by_cases e : k = l
  · simp [e, hx]
  · exact lookup_set_ne h l x e
end Map

variable {L V : Type}

/-- On valid resources, all positive shares at a location name the same
value. A finite witness also bounds the support of the shares. -/
@[ext] structure Resource (L V : Type) where
  auth : Exclusive (Map L V)
  share : L → V → Rat
  nonneg : ∀ l v, 0 ≤ share l v

private def blank : Resource L V := ⟨.unit, fun _ _ => 0, fun _ _ => Rat.le_refl⟩

private def join (a b : Resource L V) : Resource L V where
  auth := a.auth.merge b.auth
  share l v := a.share l v + b.share l v
  nonneg l v := Rat.add_nonneg (a.nonneg l v) (b.nonneg l v)

private def fits (x : Exclusive (Map L V)) (h : Map L V) : Prop := x = .unit ∨ x = .one h

private def agrees (a : Resource L V) (h : Map L V) : Prop :=
  ∀ l v, a.share l v ≤ 1 ∧ (0 < a.share l v → h.lookup l = some v)

instance resource : RA (Resource L V) where
  unit := blank
  op := join
  valid a := ∃ h, fits a.auth h ∧ agrees a h
  core _ := blank
  assoc := by
    intro a b c
    apply Resource.ext
    · change (a.auth.merge b.auth).merge c.auth = a.auth.merge (b.auth.merge c.auth)
      cases a.auth <;> cases b.auth <;> cases c.auth <;> rfl
    · exact funext fun _ => funext fun _ => Rat.add_assoc _ _ _
  comm := by
    intro a b
    apply Resource.ext
    · change a.auth.merge b.auth = b.auth.merge a.auth
      cases a.auth <;> cases b.auth <;> rfl
    · exact funext fun _ => funext fun _ => Rat.add_comm _ _
  unit_r := by
    intro a
    apply Resource.ext
    · change a.auth.merge .unit = _
      cases a.auth <;> rfl
    · exact funext fun _ => funext fun _ => Rat.add_zero _
  unit_ok := ⟨.empty, .inl rfl, fun l v => by change (0 : Rat) ≤ 1 ∧ (0 < (0 : Rat) → _); grind⟩
  valid_left := by
    rintro a b ⟨h, ha, hs⟩
    refine ⟨h, ?_, fun l v => ?_⟩
    · change fits (a.auth.merge b.auth) h at ha
      cases ea : a.auth <;> cases eb : b.auth <;> simp_all [fits, Exclusive.merge]
    · have hh := hs l v
      change a.share l v + b.share l v ≤ 1 ∧ (0 < a.share l v + b.share l v → _) at hh
      have := b.nonneg l v
      grind
  core_left := by
    intro a
    apply Resource.ext
    · rfl
    · exact funext fun _ => funext fun _ => Rat.zero_add _
  core_idem := fun _ => rfl
  core_mono := fun _ _ => ⟨blank, Resource.ext rfl (funext fun _ => funext fun _ => Rat.zero_add _)⟩

def authority (h : Map L V) : Resource L V := { blank with auth := .one h }

open Classical in
/-- A nonpositive fraction makes the fragment invalid, even by itself.
Equality of arbitrary values is needed in the logical model only. -/
noncomputable def fragment (l : L) (q : Rat) (v : V) : Resource L V where
  auth := if 0 < q then .unit else .conflict
  share k u := if k = l ∧ u = v ∧ 0 < q then q else 0
  nonneg _ _ := by split <;> grind

@[simp] private theorem share_op (a b : Resource L V) (l : L) (v : V) :
    (op a b).share l v = a.share l v + b.share l v := rfl

@[simp] private theorem share_unit (l : L) (v : V) :
    (unit : Resource L V).share l v = 0 := rfl

@[simp] private theorem share_auth (h : Map L V) (l : L) (v : V) :
    (authority h).share l v = 0 := rfl

@[simp] private theorem share_here (l : L) {q : Rat} (hq : 0 < q) (v : V) :
    (fragment l q v).share l v = q := by simp [fragment, hq]

@[simp] private theorem share_away {l k : L} (ne : k ≠ l) (q : Rat) (v u : V) :
    (fragment l q v).share k u = 0 := by simp [fragment, ne]

theorem authority_valid (h : Map L V) : valid (authority h) :=
  ⟨h, .inr rfl, fun l v => by simp only [share_auth]; grind⟩

theorem fragment_add (l : L) {p q : Rat} (hp : 0 < p) (hq : 0 < q) (v : V) :
    op (fragment l p v) (fragment l q v) = fragment l (p + q) v := by
  have hs : 0 < p + q := by grind
  apply Resource.ext
  · change Exclusive.merge _ _ = _
    simp [fragment, hp, hq, hs, Exclusive.merge]
  · funext k u
    by_cases e : k = l ∧ u = v
    · rcases e with ⟨rfl, rfl⟩
      simp [hp, hq, hs]
    · simp [fragment, hp, hq, hs, e, Rat.zero_add]

theorem fragment_valid {l : L} {q : Rat} {v : V} (ok : valid (fragment l q v)) :
    0 < q ∧ q ≤ 1 := by
  obtain ⟨h, ha, hs⟩ := ok
  by_cases hq : 0 < q
  · exact ⟨hq, by simpa [hq] using (hs l v).1⟩
  · simp [fits, fragment, hq] at ha

theorem fragment_agree {l : L} {p q : Rat} {v u : V}
    (ok : valid (op (fragment l p v) (fragment l q u))) : v = u ∧ p + q ≤ 1 := by
  have hp := (fragment_valid (valid_left ok)).1
  have hq := (fragment_valid (valid_left (b := fragment l p v) (by rw [comm]; exact ok))).1
  obtain ⟨h, _, hs⟩ := ok
  have hv := hs l v
  have hu := hs l u
  simp only [share_op, share_here _ hp, share_here _ hq] at hv hu
  have := (fragment l q u).nonneg l v
  have := (fragment l p v).nonneg l u
  have e : v = u := Option.some.inj ((hv.2 (by grind)).symm.trans (hu.2 (by grind)))
  subst u
  exact ⟨rfl, by simpa [hp, hq] using (hs l v).1⟩

private theorem authority_frame {h : Map L V} {a : Resource L V} :
    valid (op (authority h) a) ↔ a.auth = .unit ∧ agrees a h := by
  constructor
  · rintro ⟨t, ha, hs⟩
    change fits (Exclusive.merge (.one h) a.auth) t at ha
    cases ea : a.auth <;> simp [fits, ea, Exclusive.merge] at ha
    subst t
    exact ⟨rfl, fun l v => by simpa only [share_op, share_auth, Rat.zero_add] using hs l v⟩
  · rintro ⟨ha, hs⟩
    refine ⟨h, .inr ?_, fun l v => ?_⟩
    · change Exclusive.merge (.one h) a.auth = _
      rw [ha]; rfl
    · simpa only [share_op, share_auth, Rat.zero_add] using hs l v

theorem fragment_lookup {h : Map L V} {l : L} {q : Rat} {v : V}
    (ok : valid (op (authority h) (fragment l q v))) : h.lookup l = some v := by
  have hq := (fragment_valid (valid_left (b := authority h) (by rw [comm]; exact ok))).1
  exact ((authority_frame.mp ok).2 l v).2 (by simp [hq])

/- A vacant cell requires no fragment. An occupied one requires a
full share. Both leave exactly the same freedom to the frame. -/
private noncomputable def cell (l : L) : Option V → Resource L V
  | none => unit
  | some v => fragment l 1 v

private theorem cell_frame {h : Map L V} {l : L} {x : Option V}
    (hx : h.lookup l = x) (f : Resource L V) :
    valid (op (op (authority h) (cell l x)) f) ↔
      f.auth = .unit ∧ (∀ v, f.share l v = 0) ∧
      ∀ k, k ≠ l → ∀ v, f.share k v ≤ 1 ∧ (0 < f.share k v → h.lookup k = some v) := by
  have one : (0 : Rat) < 1 := by grind
  have auth : (op (cell l x) f).auth = f.auth := by
    change ((cell l x).auth).merge f.auth = _
    cases x <;> simp [cell, fragment, one, Exclusive.merge, unit, blank]
  have away (k : L) (ne : k ≠ l) (v : V) : (op (cell l x) f).share k v = f.share k v := by
    cases x <;> simp [cell, ne, Rat.zero_add]
  rw [assoc, authority_frame, auth]
  refine and_congr_right fun _ => ⟨fun hs => ⟨fun v => ?_, fun k ne v => ?_⟩, ?_⟩
  · have hh := hs l v
    have hn := f.nonneg l v
    cases x with
    | none =>
      simp only [cell, share_op, share_unit, Rat.zero_add, hx] at hh
      grind
    | some u =>
      by_cases e : v = u
      · subst u
        simp only [cell, share_op, share_here _ one] at hh
        grind
      · simp [cell, fragment, hx, e, Rat.zero_add] at hh
        grind
  · simpa only [away k ne] using hs k v
  · rintro ⟨here, other⟩ k v
    by_cases e : k = l
    · subst k
      cases x with
      | none =>
        simp only [cell, share_op, share_unit, here, Rat.zero_add]
        grind
      | some u =>
        by_cases hv : v = u
        · subst u
          simp only [cell, share_op, share_here _ one, here, Rat.add_zero, hx]
          grind
        · simp [cell, fragment, here, hv, Rat.add_zero]
          grind
    · rw [away k e]
      exact other k e v

theorem full_valid {h : Map L V} {l : L} {v : V} (hv : h.lookup l = some v) :
    valid (op (authority h) (fragment l 1 v)) := by
  have ok := (cell_frame hv unit).mpr ⟨rfl, fun _ => rfl, fun k _ u => by
    simp only [share_unit]
    grind⟩
  rwa [unit_r] at ok

section Update
variable [DecidableEq L]

private theorem change_cell {h : Map L V} {l : L} {x : Option V}
    (hx : h.lookup l = x) (y : Option V) :
    Changes (op (authority h) (cell l x)) (op (authority (h.set l y)) (cell l y)) := by
  intro f ok
  obtain ⟨ha, here, other⟩ := (cell_frame hx f).mp ok
  apply (cell_frame (h.lookup_set l y) f).mpr
  exact ⟨ha, here, fun k ne v => by rw [h.lookup_set_ne l y ne]; exact other k ne v⟩

theorem alloc_change {h : Map L V} {l : L} (fresh : h.lookup l = none) (v : V) :
    Changes (authority h) (op (authority (h.set l (some v))) (fragment l 1 v)) := by
  simpa only [cell, unit_r] using change_cell fresh (some v)

theorem store_change {h : Map L V} {l : L} {v : V} (hv : h.lookup l = some v) (u : V) :
    Changes (op (authority h) (fragment l 1 v))
      (op (authority (h.set l (some u))) (fragment l 1 u)) :=
  change_cell hv (some u)

theorem free_change {h : Map L V} {l : L} {v : V} (hv : h.lookup l = some v) :
    Changes (op (authority h) (fragment l 1 v)) (authority (h.set l none)) := by
  simpa only [cell, unit_r] using change_cell hv none

end Update

section Ownership
open BasicUpdate
open scoped Noel.Logic

variable {s : Signature} {Role : Type} [InG s Role (Resource L V)] (γ : Name Role)

/-- The state interpretation owns one authoritative finite map. -/
abbrev interp (h : Map L V) : iProp s := own γ (authority h)

/-- The client owns a positive rational share of one binding. -/
noncomputable abbrev pointsTo (l : L) (q : Rat) (v : V) : iProp s :=
  own γ (fragment l q v)

theorem share_valid (l : L) (q : Rat) (v : V) :
    pointsTo (s := s) γ l q v ⊢ₙ Connectives.pure (0 < q ∧ q ≤ 1) := by
  refine Complete.trans (own_valid γ (fragment l q v)) ?_
  exact BI.pure_spec.mpr fun h _ => BI.pure_intro (fragment_valid h)

theorem split (l : L) {p q : Rat} (hp : 0 < p) (hq : 0 < q) (v : V) :
    pointsTo (s := s) γ l (p + q) v = (pointsTo γ l p v ∗ₙ pointsTo γ l q v) := by
  unfold pointsTo
  rw [own_op, fragment_add l hp hq]

theorem halves (l : L) (v : V) :
    pointsTo (s := s) γ l 1 v = (pointsTo γ l (1/2) v ∗ₙ pointsTo γ l (1/2) v) := by
  have pos : (0 : Rat) < 1/2 := by grind
  simpa only [show (1/2 : Rat) + 1/2 = 1 by grind] using split (s := s) γ l pos pos v

theorem agree (l : L) (p q : Rat) (v u : V) :
    pointsTo (s := s) γ l p v ∗ₙ pointsTo γ l q u ⊢ₙ
      Connectives.pure (v = u ∧ p + q ≤ 1) := by
  unfold pointsTo
  rw [own_op]
  exact Complete.trans (own_valid _ _) (BI.pure_spec.mpr fun h _ => BI.pure_intro (fragment_agree h))

theorem distinct (l k : L) (v u : V) :
    pointsTo (s := s) γ l 1 v ∗ₙ pointsTo γ k 1 u ⊢ₙ Connectives.pure (l ≠ k) := by
  by_cases eq : l = k
  · subst k
    refine Complete.trans (agree γ l 1 1 v u) (BI.pure_spec.mpr fun h _ => ?_)
    have no := h.2
    exact False.elim ((show ¬ ((1 : Rat) + 1 ≤ 1) by grind) no)
  · exact BI.pure_intro eq

theorem lookup (h : Map L V) (l : L) (q : Rat) (v : V) :
    interp (s := s) γ h ∗ₙ pointsTo γ l q v ⊢ₙ Connectives.pure (h.lookup l = some v) := by
  unfold interp pointsTo
  rw [own_op]
  exact Complete.trans (own_valid _ _) (BI.pure_spec.mpr fun ok _ => BI.pure_intro (fragment_lookup ok))

variable [DecidableEq L] {h : Map L V} {l : L} {v : V}

theorem alloc (fresh : h.lookup l = none) (u : V) :
    interp (s := s) γ h ⊢ₙ upd (interp γ (h.set l (some u)) ∗ₙ pointsTo γ l 1 u) := by
  unfold interp pointsTo
  rw [own_op]
  exact own_update γ (alloc_change fresh u)

theorem store (hv : h.lookup l = some v) (u : V) :
    interp (s := s) γ h ∗ₙ pointsTo γ l 1 v ⊢ₙ
      upd (interp γ (h.set l (some u)) ∗ₙ pointsTo γ l 1 u) := by
  unfold interp pointsTo
  rw [own_op, own_op]
  exact own_update γ (store_change hv u)

theorem free (hv : h.lookup l = some v) :
    interp (s := s) γ h ∗ₙ pointsTo γ l 1 v ⊢ₙ upd (interp γ (h.set l none)) := by
  unfold interp pointsTo
  rw [own_op]
  exact own_update γ (free_change hv)

end Ownership
end Noel.Ghost.Heap
