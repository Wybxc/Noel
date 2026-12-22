import Examples.Closed
import Noel.Program.Invariant
import Noel.Vault.Storage
import Noel.Carol.Uniform

/-! A one-word machine with compare-exchange. Separate ghost slots model
the physical word, a lock ticket, client data and two worker contributions. -/
namespace Noel.Shared
open Cell Iris.Std
open Connectives MaskedUpdate
open scoped Noel.Logic

inductive Slot where
  | word
  | ticket
  | payload
  | worker (i : Bool)
  deriving DecidableEq

abbrev User := Slot → Memory

instance userRA : RA User where
  unit _ := RA.unit
  op a b i := RA.op (a i) (b i)
  valid a := ∀ i, RA.valid (a i)
  core a i := RA.core (a i)
  assoc a b c := funext fun i => RA.assoc (a i) (b i) (c i)
  comm a b := funext fun i => RA.comm (a i) (b i)
  unit_r a := funext fun i => RA.unit_r (a i)
  unit_ok _ := RA.unit_ok
  valid_left := fun h i => RA.valid_left (h i)
  core_left a := funext fun i => RA.core_left (a i)
  core_idem a := funext fun i => RA.core_idem (a i)
  core_mono := by
    intro a b
    have h := fun i => RA.core_mono (a i) (b i)
    exact ⟨fun i => Classical.choose (h i), funext fun i => Classical.choose_spec (h i)⟩

abbrev PropS := Assertion (Vault.Res User)
abbrev S := Vault.store User
abbrev V := S.vault

scoped instance updates : MaskedUpdate PropS := S.updates

def single (i : Slot) (m : Memory) : User :=
  fun j => if j = i then m else RA.unit

def full (i : Slot) (n : Nat) := single i ⟨.one n,.one n⟩
def auth (i : Slot) (n : Nat) := single i ⟨.one n,.unit⟩
def frag (i : Slot) (n : Nat) := single i ⟨.unit,.one n⟩

abbrev pt (n : Nat) : PropS := V.own (frag .word n)
abbrev ptCode (n : Nat) : Vault.Formula User := .own (frag .word n)

def world (ρ : Code) : World (lang ρ) PropS where
  state n := V.own (auth .word n)
  forkPost _ := Connectives.emp

/-- A linked client chooses the code table once for all closed contracts.
Primitive rules below still take a code table independently of Carol. -/
class Program where
  code : Code

abbrev machine [p : Program] : Carol.Local.Logic :=
  Carol.Local.ofWorld (world p.code)

attribute [scoped instance] machine

variable {ρ : Code} {E : CoPset}

theorem loadAtomic : (lang ρ).Atomic .load where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_,rfl⟩

theorem storeAtomic (n : Nat) : (lang ρ).Atomic (.store n) where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_,rfl⟩

theorem casAtomic (old new : Nat) : (lang ρ).Atomic (.cas old new) where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_,rfl⟩

abbrev userRes (u : User) : Vault.Res User :=
  { Vault.empty with user := u }

def setSlot (sl : Slot) (m : Memory) (r : Vault.Res User) : Vault.Res User :=
  { r with user := fun j => if j = sl then m else r.user j }

theorem mem_full_left {a b : Nat} {f : Memory}
    (h : RA.valid (RA.op (⟨.one a, .one b⟩ : Memory) f)) :
    f = ⟨.unit, .unit⟩ := by
  change ∃ n, permits (Vault.Exclusive.merge (.one a) f.auth) n ∧
    permits (Vault.Exclusive.merge (.one b) f.view) n at h
  obtain ⟨n, h1, h2⟩ := h
  cases f with
  | mk fa fv =>
    cases fa <;> cases fv <;> simp_all [permits, Vault.Exclusive.merge]

theorem valid_setSlot {r : Vault.Res User} {sl : Slot} {m' : Memory}
    (hr : Vault.Valid r) (hm' : RA.valid m') :
    Vault.Valid (setSlot sl m' r) := by
  refine ⟨?_, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
    hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
  intro j
  by_cases hj : j = sl
  · simpa [setSlot, hj] using hm'
  · simpa [setSlot, hj] using hr.1 j

theorem valid_op_setSlot {r f : Vault.Res User} {sl : Slot} {a b : Nat}
    {m' : Memory}
    (hvalid : Vault.Valid (RA.op r f))
    (hsl : r.user sl = ⟨.one a, .one b⟩)
    (hm' : RA.valid m') :
    Vault.Valid (RA.op (setSlot sl m' r) f) := by
  have hv := hvalid
  change Vault.Valid (Vault.join r f) at hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change RA.valid (RA.op ((setSlot sl m' r).user j) (f.user j))
    by_cases hj : j = sl
    · subst j
      have hfunit : f.user sl = ⟨.unit, .unit⟩ := by
        apply mem_full_left (a := a) (b := b)
        have hu := hv.1 sl
        change RA.valid (RA.op (r.user sl) (f.user sl)) at hu
        simpa [hsl] using hu
      have h1 : (setSlot sl m' r).user sl = m' := by simp [setSlot]
      rw [h1, hfunit]
      change RA.valid (RA.op m' (RA.unit : Memory))
      rw [RA.unit_r]
      exact hm'
    · have h1 : (setSlot sl m' r).user j = r.user j := by simp [setSlot, hj]
      rw [h1]
      have hu := hv.1 j
      change RA.valid (RA.op (r.user j) (f.user j)) at hu
      exact hu
  · exact hv.2.1
  · exact hv.2.2.1
  · exact hv.2.2.2.1
  · exact hv.2.2.2.2.1
  · exact hv.2.2.2.2.2.1
  · exact hv.2.2.2.2.2.2

theorem own_userRes_user_slot {u : User} {r : Good (Vault.Res User)}
    (h : (Assertion.own (userRes u)).holds r) {sl : Slot} {a b : Nat}
    (hu : u sl = ⟨.one a, .one b⟩) :
    r.val.user sl = ⟨.one a, .one b⟩ := by
  change Extends (userRes u) r.val at h
  obtain ⟨f, hf⟩ := h
  have hv : Vault.Valid (RA.op (userRes u) f) := by
    rw [hf]; exact r.property
  change Vault.Valid (Vault.join (userRes u) f) at hv
  have hvj := hv.1 sl
  change RA.valid (RA.op (u sl) (f.user sl)) at hvj
  have hfunit : f.user sl = ⟨.unit, .unit⟩ := by
    apply mem_full_left (a := a) (b := b)
    simpa [hu] using hvj
  have hru : r.val.user = RA.op u f.user := by
    have hf' : Vault.join (userRes u) f = r.val := hf
    have := (congrArg Vault.Res.user hf').symm
    simpa [userRes, Vault.join, Vault.empty] using this
  have hruj := congrFun hru sl
  change r.val.user sl = RA.op (u sl) (f.user sl) at hruj
  rw [hruj, hu, hfunit]
  exact RA.unit_r (⟨.one a, .one b⟩ : Memory)

theorem own_slot_update {u v : User} {sl : Slot} {a b : Nat}
    {m' : Memory}
    (hu_full : u sl = ⟨.one a, .one b⟩)
    (hagree : ∀ j, j ≠ sl → v j = u j)
    (hv_slot : v sl = m')
    (hm' : RA.valid m') :
    Assertion.own (userRes u) ⊢ₙ BasicUpdate.upd (Assertion.own (userRes v)) := by
  intro r hr
  change (Assertion.own (userRes u)).holds r at hr
  unfold BasicUpdate.upd Assertion.basic Assertion.update
  change ∃ a0 : Good (Vault.Res User), Extends a0.val r.val ∧
    (∀ f : Vault.Res User, RA.valid (RA.op a0.val f) →
      ∃ t : Good (Vault.Res User), RA.valid (RA.op t.val f) ∧
        (Assertion.own (userRes v)).holds t)
  refine ⟨r, extends_refl r.val, ?_⟩
  intro f hf
  have hr_slot : r.val.user sl = ⟨.one a, .one b⟩ :=
    own_userRes_user_slot hr hu_full
  have htvalid : Vault.Valid (setSlot sl m' r.val) := valid_setSlot r.property hm'
  refine ⟨⟨setSlot sl m' r.val, htvalid⟩, valid_op_setSlot hf hr_slot hm', ?_⟩
  change Extends (userRes v) (setSlot sl m' r.val)
  change Extends (userRes u) r.val at hr
  obtain ⟨f0, hf0⟩ := hr
  have hf0' : Vault.join (userRes u) f0 = r.val := hf0
  have hruser : r.val.user = RA.op u f0.user := by
    have := (congrArg Vault.Res.user hf0').symm
    simpa [userRes, Vault.join, Vault.empty] using this
  let g : Vault.Res User :=
    { r.val with user := fun j => if j = sl then (RA.unit : Memory) else f0.user j }
  refine ⟨g, ?_⟩
  change Vault.join (userRes v) g = setSlot sl m' r.val
  apply Vault.Res.ext
  · funext j
    by_cases hj : j = sl
    · subst j
      simp only [Vault.join, Vault.empty]
      change RA.op (v sl) (if sl = sl then (RA.unit : Memory) else f0.user sl) =
        (if sl = sl then m' else r.val.user sl)
      rw [ite_eq_left rfl, ite_eq_left rfl, hv_slot]
      exact RA.unit_r m'
    · simp only [Vault.join, Vault.empty, setSlot, g, ite_eq_right hj]
      have hop : RA.op v (fun k => if k = sl then (RA.unit : Memory) else f0.user k) j =
          RA.op (v j) (if j = sl then (RA.unit : Memory) else f0.user j) := rfl
      rw [hop, ite_eq_right hj]
      rw [hagree j hj]
      have := congrFun hruser j
      change r.val.user j = RA.op (u j) (f0.user j) at this
      exact this.symm
  · simp [setSlot, g, Vault.join, Vault.empty, Vault.Exclusive.merge]
  · funext i c; simp [setSlot, g, Vault.join, Vault.empty, Vault.Exclusive.merge]
  · funext i c; simp [setSlot, g, Vault.join, Vault.empty, Vault.Exclusive.merge]
  · funext i; simp [setSlot, g, Vault.join, Vault.empty, Vault.Exclusive.merge]
  · funext i; simp [setSlot, g, Vault.join, Vault.empty, Vault.Exclusive.merge]

theorem userRes_op (u v : User) :
    RA.op (userRes u) (userRes v) = userRes (RA.op u v) := by
  change Vault.join (userRes u) (userRes v) = userRes (RA.op u v)
  apply Vault.Res.ext
  · rfl
  · simp [Vault.join, Vault.empty, Vault.Exclusive.merge]
  · funext i c; simp [Vault.join, Vault.empty]
  · funext i c; simp [Vault.join, Vault.empty]
  · funext i; simp [Vault.join, Vault.empty]
  · funext i; simp [Vault.join, Vault.empty]

theorem valid_userRes {u : User} (hu : RA.valid u) : Vault.Valid (userRes u) := by
  simp only [Vault.Valid, Vault.empty]
  refine ⟨hu, Vault.agrees_empty, Vault.agrees_empty, ?_, ?_, ?_, ?_⟩
  · intro i; simp
  · intro i; simp
  · refine ⟨[], ?_⟩
    intro i hi
    simp at hi
  · trivial

theorem valid_auth (sl : Slot) (n : Nat) : RA.valid (auth sl n) := by
  intro j
  by_cases hj : j = sl
  · subst j
    simp [auth, single]
    exact ⟨n, Or.inr rfl, Or.inl rfl⟩
  · simp [auth, single, hj]
    exact RA.unit_ok

theorem valid_frag (sl : Slot) (n : Nat) : RA.valid (frag sl n) := by
  intro j
  by_cases hj : j = sl
  · subst j
    simp [frag, single]
    exact ⟨n, Or.inl rfl, Or.inr rfl⟩
  · simp [frag, single, hj]
    exact RA.unit_ok

theorem auth_frag_op_at (sl : Slot) (a b : Nat) :
    RA.op (auth sl a) (frag sl b) = single sl ⟨.one a, .one b⟩ := by
  funext j
  by_cases hj : j = sl
  · subst j
    have h1 : (auth sl a) sl = ⟨.one a, .unit⟩ := by simp [auth, single]
    have h2 : (frag sl b) sl = ⟨.unit, .one b⟩ := by simp [frag, single]
    have h3 : (single sl (⟨.one a, .one b⟩ : Memory)) sl = ⟨.one a, .one b⟩ := by
      simp [single]
    change RA.op ((auth sl a) sl) ((frag sl b) sl) =
      (single sl (⟨.one a, .one b⟩ : Memory)) sl
    rw [h1, h2, h3]
    rfl
  · have h1 : (auth sl a) j = RA.unit := by simp [auth, single, hj]
    have h2 : (frag sl b) j = RA.unit := by simp [frag, single, hj]
    have h3 : (single sl (⟨.one a, .one b⟩ : Memory)) j = RA.unit := by
      simp [single, hj]
    change RA.op ((auth sl a) j) ((frag sl b) j) =
      (single sl (⟨.one a, .one b⟩ : Memory)) j
    rw [h1, h2, h3]
    change RA.op (RA.unit : Memory) RA.unit = RA.unit
    exact RA.unit_r _

theorem auth_frag_op_word (a b : Nat) :
    RA.op (auth .word a) (frag .word b) = single .word ⟨.one a, .one b⟩ :=
  auth_frag_op_at .word a b

theorem mem_valid_eq {a b : Nat}
    (h : RA.valid (⟨.one a, .one b⟩ : Memory)) : a = b := by
  change ∃ n, permits (Vault.Exclusive.merge (.one a) .unit) n ∧
    permits (Vault.Exclusive.merge (.one b) .unit) n at h
  obtain ⟨n, h1, h2⟩ := h
  simp only [permits, Vault.Exclusive.merge] at h1 h2
  have ha : a = n := by
    rcases h1 with h | h
    · cases h
    · cases h; rfl
  have hb : b = n := by
    rcases h2 with h | h
    · cases h
    · cases h; rfl
  exact ha.trans hb.symm

theorem own_auth_frag_eq_at (sl : Slot) (a b : Nat) :
    V.own (auth sl a) ∗ₙ V.own (frag sl b) ⊢ₙ Connectives.pure (a = b) := by
  intro r hr
  let u : User := single sl ⟨.one a, .one b⟩
  have hvalid1 : Vault.Valid (userRes (auth sl a)) := valid_userRes (valid_auth sl a)
  have hvalid2 : Vault.Valid (userRes (frag sl b)) := valid_userRes (valid_frag sl b)
  have hEq : RA.op (userRes (auth sl a)) (userRes (frag sl b)) = userRes u := by
    rw [userRes_op]
    congr 1
    exact auth_frag_op_at sl a b
  have hSep := Vault.own_sep (U := User) hvalid1 hvalid2
  have h' : (Assertion.own (RA.op (userRes (auth sl a))
        (userRes (frag sl b)))).holds r := by
    rw [← hSep]
    exact hr
  rw [hEq] at h'
  have hslot : r.val.user sl = ⟨.one a, .one b⟩ :=
    own_userRes_user_slot (u := u) h' (sl := sl) (a := a) (b := b) (by simp [u, single])
  have hv := r.property.1 sl
  change RA.valid (r.val.user sl) at hv
  rw [hslot] at hv
  exact mem_valid_eq hv

theorem own_auth_frag_eq {a b : Nat} :
    V.own (auth .word a) ∗ₙ pt b ⊢ₙ Connectives.pure (a = b) :=
  own_auth_frag_eq_at .word a b

theorem frag_frag_conflict (sl : Slot) (a b : Nat) :
    V.own (frag sl a) ∗ₙ V.own (frag sl b) ⊢ₙ Connectives.pure False := by
  intro r hr
  have hv1 : Vault.Valid (userRes (frag sl a)) :=
    valid_userRes (valid_frag sl a)
  have hv2 : Vault.Valid (userRes (frag sl b)) :=
    valid_userRes (valid_frag sl b)
  have hSep := Vault.own_sep (U := User) hv1 hv2
  have hEqUser : RA.op (frag sl a) (frag sl b) = single sl ⟨.unit, .conflict⟩ := by
    funext j
    by_cases hj : j = sl
    · subst j
      have h1 : (frag sl a) sl = ⟨.unit, .one a⟩ := by simp [frag, single]
      have h2 : (frag sl b) sl = ⟨.unit, .one b⟩ := by simp [frag, single]
      have h3 : (single sl (⟨.unit, .conflict⟩ : Memory)) sl = ⟨.unit, .conflict⟩ := by
        simp [single]
      change RA.op ((frag sl a) sl) ((frag sl b) sl) =
        (single sl (⟨.unit, .conflict⟩ : Memory)) sl
      rw [h1, h2, h3]
      rfl
    · have h1 : (frag sl a) j = RA.unit := by simp [frag, single, hj]
      have h2 : (frag sl b) j = RA.unit := by simp [frag, single, hj]
      have h3 : (single sl (⟨.unit, .conflict⟩ : Memory)) j = RA.unit := by
        simp [single, hj]
      change RA.op ((frag sl a) j) ((frag sl b) j) =
        (single sl (⟨.unit, .conflict⟩ : Memory)) j
      rw [h1, h2, h3]
      change RA.op (RA.unit : Memory) RA.unit = RA.unit
      exact RA.unit_r _
  have h' : (Assertion.own (RA.op (userRes (frag sl a)) (userRes (frag sl b)))).holds r := by
    rw [← hSep]
    exact hr
  have hExt : Extends (RA.op (userRes (frag sl a)) (userRes (frag sl b))) r.val := h'
  have hEqRes : RA.op (userRes (frag sl a)) (userRes (frag sl b)) =
      userRes (single sl ⟨.unit, .conflict⟩) := by
    rw [userRes_op]
    exact congrArg userRes hEqUser
  obtain ⟨f, hf⟩ := hExt
  have hValA : Vault.Valid
      (RA.op (userRes (frag sl a)) (userRes (frag sl b))) := by
    have hv := r.property
    rw [← hf] at hv
    exact RA.valid_left hv
  have hVal : Vault.Valid (userRes (single sl ⟨.unit, .conflict⟩)) := by
    rwa [hEqRes] at hValA
  have hslotMem := hVal.1 sl
  have hslot : RA.valid (⟨.unit, .conflict⟩ : Memory) := by
    simpa [single] using hslotMem
  change ∃ n, permits (Vault.Exclusive.merge .unit .unit) n ∧
    permits (Vault.Exclusive.merge .conflict .unit) n at hslot
  obtain ⟨n, _, hv⟩ := hslot
  simp [permits, Vault.Exclusive.merge] at hv

theorem own_auth_frag_op (a b : Nat) :
    (V.own (auth .word a) ∗ₙ pt b) =
      Assertion.own (userRes (single .word ⟨.one a, .one b⟩)) := by
  have hv1 : Vault.Valid (userRes (auth .word a)) :=
    valid_userRes (valid_auth .word a)
  have hv2 : Vault.Valid (userRes (frag .word b)) :=
    valid_userRes (valid_frag .word b)
  have hSep := Vault.own_sep (U := User) hv1 hv2
  have h1 : V.own (auth .word a) = Assertion.own (userRes (auth .word a)) := rfl
  have h2 : pt b = Assertion.own (userRes (frag .word b)) := rfl
  rw [h1, h2, hSep, userRes_op, auth_frag_op_word]

theorem valid_op_disjoint {x y : Slot} (hxy : x ≠ y) (a b : Nat) :
    RA.valid (RA.op (auth x a) (auth y b)) := by
  intro j
  change RA.valid (RA.op ((auth x a) j) ((auth y b) j))
  by_cases hjx : j = x
  · subst j
    have hy : (auth y b) x = RA.unit := by simp [auth, single, hxy]
    have hx : (auth x a) x = ⟨.one a, .unit⟩ := by simp [auth, single]
    change RA.valid (RA.op ((auth x a) x) ((auth y b) x))
    rw [hx, hy]
    change RA.valid (RA.op (⟨.one a, .unit⟩ : Memory) (RA.unit : Memory))
    rw [RA.unit_r]
    exact ⟨a, Or.inr rfl, Or.inl rfl⟩
  · by_cases hjy : j = y
    · subst j
      have hx : (auth x a) y = RA.unit := by simp [auth, single, Ne.symm hxy]
      have hy : (auth y b) y = ⟨.one b, .unit⟩ := by simp [auth, single]
      change RA.valid (RA.op ((auth x a) y) ((auth y b) y))
      rw [hx, hy]
      change RA.valid (RA.op (RA.unit : Memory) ⟨.one b, .unit⟩)
      rw [RA.comm, RA.unit_r]
      exact ⟨b, Or.inr rfl, Or.inl rfl⟩
    · have hx : (auth x a) j = RA.unit := by simp [auth, single, hjx]
      have hy : (auth y b) j = RA.unit := by simp [auth, single, hjy]
      change RA.valid (RA.op ((auth x a) j) ((auth y b) j))
      rw [hx, hy]
      change RA.valid (RA.op (RA.unit : Memory) RA.unit)
      rw [RA.unit_r]
      exact RA.unit_ok

theorem own_user_sep {u v : User} (hu : RA.valid u) (hv : RA.valid v) :
    (V.own u ∗ₙ V.own v) = V.own (RA.op u v) := by
  have h1 : Vault.Valid (userRes u) := valid_userRes hu
  have h2 : Vault.Valid (userRes v) := valid_userRes hv
  have hSep := Vault.own_sep (U := User) h1 h2
  rw [userRes_op] at hSep
  exact hSep

theorem basic_to_shift {E : CoPset} {P : PropS} :
    BasicUpdate.upd P ⊢ₙ S.shift E E P :=
  Fiber.Update.basic_world S.pool (fun _ : Unit => E) (fun _ => P) ()

theorem insert_pure {p : Prop} (hp : p) (P : PropS) :
    P ⊢ₙ Connectives.pure p ∗ₙ P := by
  rw [BI.pure_eq_emp hp, BI.unit]
  exact Complete.refl

theorem user_op_at (f g : User) (j : Slot) :
    (RA.op f g) j = RA.op (f j) (g j) := rfl

theorem valid_full_slot (t : Nat) : RA.valid (⟨.one t, .one t⟩ : Memory) := by
  change ∃ n, permits (Vault.Exclusive.merge (.one t) .unit) n ∧
    permits (Vault.Exclusive.merge (.one t) .unit) n
  refine ⟨t, ?_, ?_⟩ <;> simp [permits, Vault.Exclusive.merge]

theorem upd_sep {P Q : PropS} :
    BasicUpdate.upd P ∗ₙ BasicUpdate.upd Q ⊢ₙ BasicUpdate.upd (P ∗ₙ Q) := by
  have h1 : BasicUpdate.upd P ∗ₙ BasicUpdate.upd Q ⊢ₙ
      BasicUpdate.upd (P ∗ₙ BasicUpdate.upd Q) :=
    BasicUpdate.frame_right (P := P) (R := BasicUpdate.upd Q)
  have h2 : P ∗ₙ BasicUpdate.upd Q ⊢ₙ BasicUpdate.upd (P ∗ₙ Q) := by
    have hstep : P ∗ₙ BasicUpdate.upd Q ⊢ₙ BasicUpdate.upd (Q ∗ₙ P) :=
      Complete.trans BI.sep_symm (BasicUpdate.frame_right (P := Q) (R := P))
    exact Complete.trans hstep
      (BasicUpdate.mono (BI.entails_of_eq (BI.comm (P := Q) (Q := P))))
  refine Complete.trans h1 ?_
  exact Complete.trans (BasicUpdate.mono h2) BasicUpdate.trans

theorem shift_basic {E F : CoPset} {P Q : PropS}
    (h : P ⊢ₙ BasicUpdate.upd Q) :
    S.shift E F emp ∗ₙ P ⊢ₙ S.shift E F Q := by
  rw [S.shift_eq (E := E) (F := F) (P := Q)]
  apply BI.wand_intro
  have hpool : S.shift E F emp ∗ₙ S.pool E ⊢ₙ BasicUpdate.upd (S.pool F) := by
    have hstep : S.shift E F emp ∗ₙ S.pool E ⊢ₙ
        BasicUpdate.upd (S.pool F ∗ₙ emp) := by
      change (S.pool E -∗ₙ BasicUpdate.upd (S.pool F ∗ₙ emp)) ∗ₙ S.pool E ⊢ₙ _
      exact BI.wand_elim Complete.refl
    have hs : S.pool F ∗ₙ emp ⊢ₙ S.pool F :=
      (BI.sep_emp (A := PropS) (P := S.pool F)).mp
    exact Complete.trans hstep (BasicUpdate.mono hs)
  have hComb : ((S.shift E F emp ∗ₙ P) ∗ₙ S.pool E) ⊢ₙ
      BasicUpdate.upd (S.pool F) ∗ₙ BasicUpdate.upd Q := by
    have heq : ((S.shift E F emp ∗ₙ P) ∗ₙ S.pool E) =
        ((S.shift E F emp ∗ₙ S.pool E) ∗ₙ P) := by ac_rfl
    rw [heq]
    exact BI.sep_mono hpool h
  exact Complete.trans hComb upd_sep

theorem pure_uses {p : Prop} {P Q : PropS}
    (hpq : P ⊢ₙ Connectives.pure p) (h : p → P ⊢ₙ Q) : P ⊢ₙ Q := by
  intro r hr
  exact (h (hpq r hr)) r hr

/-- Physical ownership for a deterministic, non-forking transition.
The state authority and the client view must be updated together. -/
theorem primitive {e : Expr} {s t v : Nat}
    (step : Step ρ e s (.ret v) t [])
    (only : ∀ e' t' fs, Step ρ e s e' t' fs → e' = .ret v ∧ t' = t ∧ fs = []) :
    pt s ⊢ₙ wp (world ρ) E e (fun r => Connectives.pure (r = v) ∗ₙ pt t) := by
  let w : World (lang ρ) PropS := world ρ
  let X : Family (lang ρ) PropS := FP.greatest (stepWP w)
  let Q : Nat → PropS := fun r => Connectives.pure (r = v) ∗ₙ pt t
  change pt s ⊢ₙ wp w E e Q
  refine Complete.trans ?_ (wp_unfold w E e Q).mpr
  change pt s ⊢ₙ stepWP w (FP.greatest (stepWP w)) ⟨E, e, Q⟩
  rw [stepWP_eq]
  have hn : (lang ρ).toVal e = none := (lang ρ).no_value_step step
  have hn' : asVal e = none := hn
  dsimp only
  rw [hn']
  apply BI.all_intro
  intro s0
  apply BI.wand_intro
  have heq : pt s ∗ₙ w.state s0 ⊢ₙ Connectives.pure (s0 = s) :=
    Complete.trans BI.sep_symm (own_auth_frag_eq (a := s0) (b := s))
  refine pure_uses heq ?_
  intro hs0
  subst s0
  let A : PropS := shift ∅ E emp ∗ₙ (w.state s ∗ₙ pt s)
  have hGoal : w.state s ∗ₙ pt s ⊢ₙ
      shift E ∅ (Connectives.pure ((lang ρ).Reducible e s) ∧ₙ
        all fun e' => all fun s' => all fun fs =>
          Connectives.pure ((lang ρ).step e s e' s' fs) →ₙ
            shift ∅ E (w.state s' ∗ₙ X ⟨E, e', Q⟩ ∗ₙ children w X fs)) := by
    refine Complete.trans
      (MaskedUpdate.reserve (E := E) (F := ∅)
        (P := w.state s ∗ₙ pt s) (LawfulSet.empty_subset (s := E))) ?_
    refine MaskedUpdate.mono ?_
    change A ⊢ₙ _
    refine BI.and_intro (BI.pure_intro ⟨.ret v, t, [], step⟩) ?_
    refine BI.all_intro fun e' => BI.all_intro fun s' => BI.all_intro fun fs =>
      BI.pure_imp fun hist => ?_
    obtain ⟨he', hs', hfs⟩ := only e' s' fs hist
    subst e'
    subst s'
    subst fs
    have hPtX : pt t ⊢ₙ X ⟨E, .ret v, Q⟩ := by
      have hQv : pt t ⊢ₙ Q v := by
        change pt t ⊢ₙ Connectives.pure (v = v) ∗ₙ pt t
        rw [BI.pure_eq_emp rfl, BI.unit]
        exact Complete.refl
      refine Complete.trans hQv ?_
      exact Complete.trans (wp_return w (E := E) (Q := Q) v)
        (BI.entails_of_eq (wp_eq w E (.ret v) Q))
    have hTarget : w.state t ∗ₙ pt t ⊢ₙ
        w.state t ∗ₙ X ⟨E, .ret v, Q⟩ ∗ₙ children w X [] := by
      have hChild : children w X [] = emp := rfl
      rw [hChild]
      refine BI.sep_right ?_
      exact Complete.trans hPtX BI.sep_emp.mpr
    let u : User := full .word s
    let v' : User := full .word t
    have hOwnUpd : Assertion.own (userRes u) ⊢ₙ
        BasicUpdate.upd (Assertion.own (userRes v')) := by
      refine own_slot_update (u := u) (v := v') (sl := .word)
        (a := s) (b := s) (m' := ⟨.one t, .one t⟩) ?_ ?_ ?_ (valid_full_slot t)
      · simp [u, full, single]
      · intro j hj
        simp [u, v', full, single, hj]
      · simp [v', full, single]
    have hSrc : (w.state s ∗ₙ pt s) = Assertion.own (userRes u) := by
      change (V.own (auth .word s) ∗ₙ pt s) = Assertion.own (userRes u)
      simpa [u, full] using own_auth_frag_op (a := s) (b := s)
    have hDst : Assertion.own (userRes v') ⊢ₙ
        w.state t ∗ₙ X ⟨E, .ret v, Q⟩ ∗ₙ children w X [] := by
      have hEq : Assertion.own (userRes v') = (w.state t ∗ₙ pt t) := by
        change Assertion.own (userRes v') = (V.own (auth .word t) ∗ₙ pt t)
        simpa [v', full] using (own_auth_frag_op (a := t) (b := t)).symm
      exact Complete.trans (BI.entails_of_eq hEq) hTarget
    have hUpd : w.state s ∗ₙ pt s ⊢ₙ
        BasicUpdate.upd (w.state t ∗ₙ X ⟨E, .ret v, Q⟩ ∗ₙ children w X []) := by
      refine Complete.trans (BI.entails_of_eq hSrc) ?_
      exact Complete.trans hOwnUpd (BasicUpdate.mono hDst)
    exact shift_basic hUpd
  exact Complete.trans BI.sep_symm hGoal

theorem read (s : Nat) :
    pt s ⊢ₙ wp (world ρ) E .load (fun r => Connectives.pure (r = s) ∗ₙ pt s) :=
  primitive .load (by intro _ _ _ h; cases h; exact ⟨rfl,rfl,rfl⟩)

theorem write (s v : Nat) :
    pt s ⊢ₙ wp (world ρ) E (.store v) (fun r => Connectives.pure (r = 0) ∗ₙ pt v) :=
  primitive .store (by intro _ _ _ h; cases h; exact ⟨rfl,rfl,rfl⟩)

theorem cas (s old new : Nat) :
    pt s ⊢ₙ wp (world ρ) E (.cas old new)
      (fun r => Connectives.pure (r = s) ∗ₙ pt (if s = old then new else s)) :=
  primitive .cas (by intro _ _ _ h; cases h; exact ⟨rfl,rfl,rfl⟩)

/-- Open exactly one registered row for one atomic machine instruction. -/
theorem openAtomic (N : Namespace) (c : Vault.Formula User) {e : Expr}
    (a : (lang ρ).Atomic e) (R : PropS) (Q : Nat → PropS)
    (body : V.denote c ∗ₙ R ⊢ₙ wp (world ρ) (⊤ \ nclose N) e (fun v => V.denote c ∗ₙ Q v)) :
    V.token N c ∗ₙ R ⊢ₙ wp (world ρ) ⊤ e Q :=
  S.atomic (world ρ) (Vault.store_valid User) CoPset.subseteq_top c a R Q body

theorem spawn (child : Expr) :
    wp (world ρ) ⊤ child (fun _ => Connectives.emp) ⊢ₙ
      wp (world ρ) ⊤ (.fork child) (fun v => Connectives.pure (v = 0)) :=
  wp_fork (world ρ) (child := child)
    ⟨rfl,fun _ => Step.fork,by intro s t s' fs h; cases h; exact ⟨rfl,rfl,rfl⟩⟩

/-- A composed user resource can be split between the state and the caller. -/
theorem splitOwn (a b : User) :
    V.own (RA.op a b) ⊢ₙ V.own a ∗ₙ V.own b := by
  let ua : Vault.Res User := { Vault.empty with user := a }
  let ub : Vault.Res User := { Vault.empty with user := b }
  let uab : Vault.Res User := { Vault.empty with user := RA.op a b }
  have validUser : ∀ u : User, RA.valid u → Vault.Valid
      ({ Vault.empty with user := u } : Vault.Res User) := by
    intro u hu
    simp only [Vault.Valid, Vault.empty]
    refine ⟨hu, Vault.agrees_empty, Vault.agrees_empty, ?_, ?_, ?_, ?_⟩
    · intro i; simp
    · intro i; simp
    · refine ⟨[], ?_⟩
      intro i hi
      simp at hi
    · trivial
  intro r hr
  change Extends uab r.val at hr
  obtain ⟨f, hf⟩ := hr
  have huab : Vault.Valid uab := by
    have hv : RA.valid (RA.op uab f) := by
      rw [hf]
      exact r.property
    exact @RA.valid_left (Vault.Res User) _ _ f hv
  simp only [Vault.Valid, Vault.empty, uab] at huab
  have ha : RA.valid a := RA.valid_left huab.1
  have hb : RA.valid b := by
    apply RA.valid_left (b := a)
    rw [RA.comm]
    exact huab.1
  have hua : Vault.Valid ua := by
    dsimp only [ua]
    exact validUser a ha
  have hub : Vault.Valid ub := by
    dsimp only [ub]
    exact validUser b hb
  have hjoin : RA.op ua ub = uab := by
    change Vault.join ua ub = uab
    apply Vault.Res.ext <;>
      simp [ua, ub, uab, Vault.join, Vault.empty, Vault.Exclusive.merge]
  have hown : V.own (RA.op a b) = (V.own a ∗ₙ V.own b) := by
    change Assertion.own uab = (Assertion.own ua ∗ₙ Assertion.own ub)
    rw [← hjoin]
    exact (Vault.own_sep hua hub).symm
  rw [← hown]
  change Extends uab r.val
  exact ⟨f, hf⟩

/-- Close an execution with its actual starting cell and ghost resources. -/
theorem safe (u : User) {e : Expr} {s : Nat} {φ : Nat → Prop}
    (ok : RA.valid (RA.op (auth .word s) u))
    (spec : V.own u ⊢ₙ wp (world ρ) ⊤ e (fun v => Connectives.pure (φ v))) :
    (lang ρ).Safe e s φ := by
  apply adequacy S (world ρ)
  refine ⟨⟨_,Vault.start_valid ok⟩, ?_⟩
  exact BI.sep_right (Complete.trans (splitOwn (auth .word s) u) (BI.sep_right spec))
    _ (Vault.start_pool ok)

theorem initWord (s : Nat) : RA.valid (RA.op (auth .word s) (frag .word s)) := by
  intro i
  cases i
  · exact ⟨s,Or.inr rfl,Or.inr rfl⟩
  all_goals exact ⟨s,Or.inl rfl,Or.inl rfl⟩

end Noel.Shared
