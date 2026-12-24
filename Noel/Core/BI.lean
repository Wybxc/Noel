import Noel.Core.BI.Base
import Noel.Core.Resource

/-! Resource model of the abstract BI and basic update interface. -/
namespace Noel.Assertion
open scoped Noel.Logic
variable {R : Type} [RA R]

instance base : OrderOps (Assertion R) where
  entails P Q := ∀ r, P.holds r → Q.holds r

theorem ext {P Q : Assertion R} (h : P ⊣⊢ₙ Q) : P = Q := by
  have e : P.holds = Q.holds := funext fun r => propext ⟨h.mp r, h.mpr r⟩
  cases P
  cases Q
  cases e
  rfl

instance complete : Complete (Assertion R) where
  meet S := ⟨fun r => ∀ p, S p → p.holds r, fun h a p e => p.grow h (a p e)⟩
  join S := ⟨fun r => ∃ p, S p ∧ p.holds r,
    fun h => fun ⟨p, e, a⟩ => ⟨p, e, p.grow h a⟩⟩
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
  unit_equiv := by
    intro P
    constructor
    · rintro _ ⟨a,b,h,_,p⟩
      exact P.grow (extends_trans ⟨a.val, RA.comm _ _⟩ h) p
    · intro r p
      exact ⟨⟨RA.unit, RA.unit_ok⟩,r,by rw [RA.comm, RA.unit_r]; exact extends_refl _,trivial,p⟩
  comm_equiv := BI.equiv_iff.mp swap
  assoc_equiv := by
    intro P Q T
    refine ⟨assoc_l, ?_⟩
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

/-- All members of a family are tested at the same core. This lets Carol
retain a universally quantified family of boxed contracts. -/
instance persistentlyForall : Jingle.BI.BIPersistentlyForall (Assertion R) where
  persistently_sForall_2 S := by
    intro r h p hp
    obtain ⟨_, inc, use⟩ := h _ ⟨p, rfl⟩
    exact use r inc hp

/-- A witness at the resource core also witnesses the existential of the
persistent family. No choice of witnesses across distinct resources is needed. -/
instance persistentlyExist : Jingle.BI.BIPersistentlyExist (Assertion R) where
  persistently_sExists_1 S := by
    rintro r ⟨p, hp, use⟩
    exact ⟨_, ⟨p, rfl⟩, hp, use⟩

instance affine : BIAffine (Assertion R) := ⟨fun _ _ => trivial⟩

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
