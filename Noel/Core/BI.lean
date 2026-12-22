import Noel.Core.Resource

/-! A complete order for recursion, a closed monoidal structure for separation,
and independent capabilities for persistence, weakening and updates. -/
namespace Noel

class OrderOps (A : Type) where
  entails : A → A → Prop
  meet : (A → Prop) → A
  join : (A → Prop) → A

open OrderOps
namespace Logic
scoped infix:26 " ⊢ₙ " => OrderOps.entails
end Logic
open scoped Logic

structure Equivalent {A : Type} [OrderOps A] (P Q : A) : Prop where
  mp : P ⊢ₙ Q
  mpr : Q ⊢ₙ P

namespace Logic
scoped infix:26 " ⊣⊢ₙ " => Equivalent
end Logic

class Complete (A : Type) extends OrderOps A where
  refl {P : A} : P ⊢ₙ P
  trans {P Q T : A} : (P ⊢ₙ Q) → (Q ⊢ₙ T) → P ⊢ₙ T
  antisymm {P Q : A} : (P ⊢ₙ Q) → (Q ⊢ₙ P) → P = Q
  meet_spec {P : A} {S : A → Prop} : (P ⊢ₙ meet S) ↔ ∀ Q, S Q → P ⊢ₙ Q
  join_spec {S : A → Prop} {Q : A} : (join S ⊢ₙ Q) ↔ ∀ P, S P → P ⊢ₙ Q

class Connectives (A : Type) where
  emp : A
  pure : Prop → A
  and : A → A → A
  or : A → A → A
  imp : A → A → A
  sep : A → A → A
  wand : A → A → A

namespace Logic
scoped infixr:36 " ∗ₙ " => Connectives.sep
scoped infixr:33 " ∧ₙ " => Connectives.and
scoped infixr:31 " ∨ₙ " => Connectives.or
scoped infixr:28 " →ₙ " => Connectives.imp
scoped infixr:27 " -∗ₙ " => Connectives.wand
end Logic

open Connectives

/-- Complete BI. Both implications are residuals. There is no time parameter. -/
class BI (A : Type) extends Complete A, Connectives A where
  pure_spec {p : Prop} {Q : A} : (Connectives.pure p ⊢ₙ Q) ↔ (p → ∀ P : A, P ⊢ₙ Q)
  and_spec {P Q T : A} : (P ⊢ₙ Q ∧ₙ T) ↔ (P ⊢ₙ Q) ∧ (P ⊢ₙ T)
  or_spec {P Q T : A} : (P ∨ₙ Q ⊢ₙ T) ↔ (P ⊢ₙ T) ∧ (Q ⊢ₙ T)
  imp_adj {P Q T : A} : (P ∧ₙ Q ⊢ₙ T) ↔ (P ⊢ₙ Q →ₙ T)
  unit {P : A} : (emp ∗ₙ P) = P
  comm {P Q : A} : (P ∗ₙ Q) = (Q ∗ₙ P)
  assoc {P Q T : A} : ((P ∗ₙ Q) ∗ₙ T) = (P ∗ₙ (Q ∗ₙ T))
  wand_adj {P Q T : A} : (P ∗ₙ Q ⊢ₙ T) ↔ (P ⊢ₙ Q -∗ₙ T)

abbrev all {A : Type} [OrderOps A] {ι : Sort _} (P : ι → A) : A :=
  meet fun p => ∃ i, P i = p

abbrev someOf {A : Type} [OrderOps A] {ι : Sort _} (P : ι → A) : A :=
  join fun p => ∃ i, P i = p

namespace BI
section Order
variable {A : Type} [Complete A] {P Q T : A}
variable {ι : Sort _} {F G : ι → A}

theorem entails_refl : P ⊢ₙ P := Complete.refl
theorem entails_trans (h : P ⊢ₙ Q) (k : Q ⊢ₙ T) : P ⊢ₙ T := Complete.trans h k
theorem equiv_iff : P = Q ↔ P ⊣⊢ₙ Q :=
  ⟨by rintro rfl; exact ⟨entails_refl, entails_refl⟩, fun h => Complete.antisymm h.mp h.mpr⟩

theorem sForall_intro {S : A → Prop} (h : ∀ a, S a → P ⊢ₙ a) : P ⊢ₙ meet S :=
  Complete.meet_spec.mpr h

theorem sForall_elim {S : A → Prop} (h : S P) : meet S ⊢ₙ P :=
  Complete.meet_spec.mp (entails_refl (P := meet S)) P h

theorem sExists_intro {S : A → Prop} (h : S P) : P ⊢ₙ join S :=
  Complete.join_spec.mp (entails_refl (P := join S)) P h

theorem sExists_elim {S : A → Prop} (h : ∀ a, S a → a ⊢ₙ P) : join S ⊢ₙ P :=
  Complete.join_spec.mpr h

theorem all_intro (h : ∀ i, P ⊢ₙ F i) : P ⊢ₙ all F := by
  apply sForall_intro
  rintro _ ⟨i, rfl⟩
  exact h i

theorem all_elim (i : ι) : all F ⊢ₙ F i := sForall_elim ⟨i, rfl⟩

theorem all_mono (h : ∀ i, F i ⊢ₙ G i) : all F ⊢ₙ all G :=
  all_intro fun i => entails_trans (all_elim i) (h i)

theorem some_intro (i : ι) : F i ⊢ₙ someOf F := sExists_intro ⟨i, rfl⟩

theorem some_elim (h : ∀ i, F i ⊢ₙ P) : someOf F ⊢ₙ P := by
  apply sExists_elim
  rintro _ ⟨i, rfl⟩
  exact h i
end Order

variable {A : Type} [BI A] {P Q T R : A} {p : Prop}

theorem pure_intro (hp : p) : P ⊢ₙ Connectives.pure p :=
  pure_spec.mp entails_refl hp P

theorem pure_elim' (h : p → Connectives.pure True ⊢ₙ P) : Connectives.pure p ⊢ₙ P :=
  pure_spec.mpr fun hp _ => entails_trans (pure_intro trivial) (h hp)

theorem and_intro (h : P ⊢ₙ Q) (k : P ⊢ₙ T) : P ⊢ₙ Q ∧ₙ T := and_spec.mpr ⟨h,k⟩
theorem and_elim_l : P ∧ₙ Q ⊢ₙ P := (and_spec.mp entails_refl).1
theorem and_elim_r : P ∧ₙ Q ⊢ₙ Q := (and_spec.mp entails_refl).2
theorem and_right (h : Q ⊢ₙ T) : P ∧ₙ Q ⊢ₙ P ∧ₙ T :=
  and_intro and_elim_l (entails_trans and_elim_r h)

theorem or_elim (h : P ⊢ₙ T) (k : Q ⊢ₙ T) : P ∨ₙ Q ⊢ₙ T := or_spec.mpr ⟨h,k⟩
theorem or_intro_l : P ⊢ₙ P ∨ₙ Q := (or_spec.mp entails_refl).1
theorem or_intro_r : Q ⊢ₙ P ∨ₙ Q := (or_spec.mp entails_refl).2
theorem or_left (h : P ⊢ₙ Q) : P ⊢ₙ Q ∨ₙ T := entails_trans h or_intro_l
theorem or_right (h : P ⊢ₙ T) : P ⊢ₙ Q ∨ₙ T := entails_trans h or_intro_r
theorem witness {ι : Sort _} {F : ι → A} (i : ι) (h : P ⊢ₙ F i) : P ⊢ₙ someOf F :=
  entails_trans h (some_intro i)
theorem imp_intro (h : P ∧ₙ Q ⊢ₙ T) : P ⊢ₙ Q →ₙ T := imp_adj.mp h
theorem imp_elim (h : P ⊢ₙ Q →ₙ T) : P ∧ₙ Q ⊢ₙ T := imp_adj.mpr h
theorem imp_right (h : Q ⊢ₙ T) : (P →ₙ Q) ⊢ₙ P →ₙ T :=
  imp_intro (entails_trans (imp_elim entails_refl) h)

theorem pure_imp (h : p → P ⊢ₙ Q) : P ⊢ₙ Connectives.pure p →ₙ Q :=
  imp_intro (entails_trans (and_intro and_elim_r and_elim_l)
    (imp_elim (pure_spec.mpr fun hp _ => imp_intro (entails_trans and_elim_r (h hp)))))

theorem emp_sep : emp ∗ₙ P ⊣⊢ₙ P := equiv_iff.mp unit
theorem sep_emp : P ∗ₙ emp ⊣⊢ₙ P := equiv_iff.mp (comm.trans unit)
theorem sep_symm : P ∗ₙ Q ⊢ₙ Q ∗ₙ P := (equiv_iff.mp comm).mp
theorem sep_assoc_l : (P ∗ₙ Q) ∗ₙ T ⊢ₙ P ∗ₙ Q ∗ₙ T := (equiv_iff.mp assoc).mp

theorem wand_intro (h : P ∗ₙ Q ⊢ₙ T) : P ⊢ₙ Q -∗ₙ T := wand_adj.mp h
theorem wand_elim (h : P ⊢ₙ Q -∗ₙ T) : P ∗ₙ Q ⊢ₙ T := wand_adj.mpr h
theorem sep_left (h : P ⊢ₙ Q) : P ∗ₙ R ⊢ₙ Q ∗ₙ R :=
  wand_elim (entails_trans h (wand_intro entails_refl))
theorem sep_right (h : P ⊢ₙ Q) : R ∗ₙ P ⊢ₙ R ∗ₙ Q :=
  entails_trans sep_symm (entails_trans (sep_left h) sep_symm)
theorem sep_mono (h : P ⊢ₙ Q) (k : T ⊢ₙ R) : P ∗ₙ T ⊢ₙ Q ∗ₙ R :=
  entails_trans (sep_left h) (sep_right k)
theorem wand_right (h : Q ⊢ₙ T) : (P -∗ₙ Q) ⊢ₙ P -∗ₙ T :=
  wand_intro (entails_trans (wand_elim entails_refl) h)

end BI

class Persistence (A : Type) [BI A] where
  keep : A → A
  mono {P Q : A} : (P ⊢ₙ Q) → keep P ⊢ₙ keep Q
  idem {P : A} : keep P ⊢ₙ keep (keep P)
  unit : emp ⊢ₙ keep emp
  conj {P Q : A} : keep P ∧ₙ keep Q ⊢ₙ keep (P ∧ₙ Q)
  absorb {P Q : A} : keep P ∗ₙ Q ⊢ₙ keep P
  split {P Q : A} : keep P ∧ₙ Q ⊢ₙ P ∗ₙ Q

abbrev box {A : Type} [BI A] [Persistence A] (P : A) : A := emp ∧ₙ Persistence.keep P

class Affine (A : Type) [BI A] : Prop where
  drop {P : A} : P ⊢ₙ emp

class BasicUpdate (A : Type) [BI A] where
  upd : A → A
  intro {P : A} : P ⊢ₙ upd P
  mono {P Q : A} : (P ⊢ₙ Q) → upd P ⊢ₙ upd Q
  trans {P : A} : upd (upd P) ⊢ₙ upd P
  frame_right {P R : A} : upd P ∗ₙ R ⊢ₙ upd (P ∗ₙ R)

end Noel

namespace Noel.Assertion
open scoped Noel.Logic
variable {R : Type} [RA R]

instance base : OrderOps (Assertion R) where
  entails P Q := ∀ r, P.holds r → Q.holds r
  meet S := ⟨fun r => ∀ p, S p → p.holds r, fun h a p e => p.grow h (a p e)⟩
  join S := ⟨fun r => ∃ p, S p ∧ p.holds r,
    fun h => fun ⟨p, e, a⟩ => ⟨p, e, p.grow h a⟩⟩

theorem ext {P Q : Assertion R} (h : P ⊣⊢ₙ Q) : P = Q := by
  have e : P.holds = Q.holds := funext fun r => propext ⟨h.mp r, h.mpr r⟩
  cases P
  cases Q
  cases e
  rfl

instance complete : Complete (Assertion R) where
  refl := fun _ h => h
  trans := fun f g r h => g r (f r h)
  antisymm := fun f g => ext ⟨f,g⟩
  meet_spec := ⟨fun h p hp r a => h r a p hp, fun h r a p hp => h p hp r a⟩
  join_spec := ⟨fun h p hp r a => h r ⟨p,hp,a⟩, by
    rintro h r ⟨p,hp,a⟩
    exact h p hp r a⟩

instance connectives : Connectives (Assertion R) where
  emp := ⟨fun _ => True, fun _ _ => trivial⟩
  pure p := ⟨fun _ => p, fun _ h => h⟩
  and P Q := ⟨fun r => P.holds r ∧ Q.holds r, fun h a => ⟨P.grow h a.1, Q.grow h a.2⟩⟩
  or P Q := ⟨fun r => P.holds r ∨ Q.holds r, fun h a => Or.imp (P.grow h) (Q.grow h) a⟩
  imp P Q := up fun r => ∀ s : Good R, Extends r.val s.val → P.holds s → Q.holds s
  sep := Assertion.sep
  wand := Assertion.wand

private theorem lift_left {x y : R} (h : Extends x y) (z : R) :
    Extends (RA.op x z) (RA.op y z) := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨f, by rw [RA.assoc, RA.comm z, ← RA.assoc]⟩

private theorem valid_of_le {a b : R} (h : Extends a b) (v : RA.valid b) : RA.valid a := by
  obtain ⟨f, rfl⟩ := h
  exact RA.valid_left v

private theorem assoc_l {P Q T : Assertion R} :
    (P ∗ₙ Q) ∗ₙ T ⊢ₙ P ∗ₙ Q ∗ₙ T := by
  rintro r ⟨ab,c,h,⟨a,b,g,p,q⟩,t⟩
  have k := extends_trans (lift_left g c.val) h
  rw [RA.assoc, RA.comm a.val] at k
  let bc : Good R := ⟨_, RA.valid_left (valid_of_le k r.property)⟩
  exact ⟨a,bc, by rw [RA.comm]; exact k, p, b,c,extends_refl _,q,t⟩

private theorem swap {P Q : Assertion R} : (P ∗ₙ Q) = (Q ∗ₙ P) := by
  apply Complete.antisymm <;> rintro _ ⟨a,b,e,p,q⟩ <;>
    exact ⟨b,a,by rw [RA.comm]; exact e,q,p⟩

instance bi : BI (Assertion R) where
  pure_spec := ⟨fun h hp _ r _ => h r hp, fun h r hp => h hp Connectives.emp r trivial⟩
  and_spec := ⟨fun h => ⟨fun r a => (h r a).1,fun r a => (h r a).2⟩,
    fun h r a => ⟨h.1 r a,h.2 r a⟩⟩
  or_spec := ⟨fun h => ⟨fun r a => h r (.inl a),fun r a => h r (.inr a)⟩,
    fun h r a => Or.elim a (h.1 r) (h.2 r)⟩
  imp_adj := by
    intro P Q T
    refine ⟨fun f r h => ⟨r, extends_refl _, fun s hs a => f s ⟨P.grow hs h, a⟩⟩, ?_⟩
    intro f r h
    obtain ⟨_,e,u⟩ := f r h.1
    exact u r e h.2
  unit := by
    intro P
    apply Complete.antisymm
    · rintro _ ⟨a,b,h,_,p⟩
      exact P.grow (extends_trans ⟨a.val, RA.comm _ _⟩ h) p
    · intro r p
      exact ⟨⟨RA.unit, RA.unit_ok⟩,r,by rw [RA.comm, RA.unit_r]; exact extends_refl _,trivial,p⟩
  comm := swap
  assoc := by
    intro P Q T
    apply Complete.antisymm assoc_l
    rw [swap (P := P), swap (P := Q) (Q := T), swap (P := P ∗ₙ Q), swap (P := P) (Q := Q)]
    exact assoc_l
  wand_adj := by
    intro P Q T
    constructor
    · exact fun f r h => ⟨r, extends_refl _, fun a b g q => f b ⟨r,a,g,h,q⟩⟩
    · rintro f r ⟨a,b,g,p,q⟩
      obtain ⟨x,e,k⟩ := f a p
      exact k b r (extends_trans (lift_left e b.val) g) q

instance persistence : Persistence (Assertion R) where
  keep := persist
  mono := fun h r => h (coreOf r)
  idem := by
    intro P r h
    exact P.grow (by change Extends (RA.core r.val) (RA.core (RA.core r.val))
                     rw [RA.core_idem]; exact extends_refl _) h
  unit := fun _ h => h
  conj := fun _ h => h
  absorb := by
    rintro P Q r ⟨a,b,g,p,_⟩
    exact (persist P).grow (extends_trans ⟨b.val, rfl⟩ g) p
  split := fun r h => ⟨coreOf r,r,by
    change Extends (RA.op (RA.core r.val) r.val) r.val
    rw [RA.core_left]
    exact extends_refl _,h.1,h.2⟩

instance affine : Affine (Assertion R) := ⟨fun _ _ => trivial⟩

instance basic : BasicUpdate (Assertion R) where
  upd := update
  intro := fun r h => ⟨r, extends_refl _, fun _ v => ⟨r,v,h⟩⟩
  mono := by
    rintro _ _ h _ ⟨r, e, a⟩
    refine ⟨r,e,fun f hf => ?_⟩
    obtain ⟨s, hs, p⟩ := a f hf
    exact ⟨s,hs,h s p⟩
  trans := by
    rintro P _ ⟨r,e,h⟩
    refine ⟨r,e,fun f v => ?_⟩
    obtain ⟨t,ht,a,g,u⟩ := h f v
    exact u f (valid_of_le (lift_left g _) ht)
  frame_right := by
    rintro P Q y ⟨a,b,e,⟨r,g,h⟩,q⟩
    let t : Good R := ⟨_, valid_of_le (lift_left g b.val) (valid_of_le e y.property)⟩
    refine ⟨t,extends_trans (lift_left g _) e,fun f v => ?_⟩
    change RA.valid (RA.op (RA.op r.val b.val) f) at v
    rw [RA.assoc] at v
    obtain ⟨s,k,p⟩ := h (RA.op b.val f) v
    rw [← RA.assoc] at k
    exact ⟨⟨_,RA.valid_left k⟩,k,s,b,extends_refl _,p,q⟩

end Noel.Assertion
