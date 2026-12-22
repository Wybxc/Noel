import LaterFree.Core.Resource
import Iris.BI.Updates

/-! Discrete interpretation of the proof-mode interface. All operations have
definitions. Pending laws carry stable IDs in docs/ProofStatus.md. -/
namespace LaterFree.Assertion
open Iris Iris.BI

variable {R : Type} [RA R]

instance metric : COFE (Assertion R) := COFE.ofDiscrete _

instance base : BIBase (Assertion R) where
  Entails P Q := ∀ r, P.holds r → Q.holds r
  emp := ⟨fun _ => True, fun _ _ => trivial⟩
  pure p := ⟨fun _ => p, fun _ h => h⟩
  and P Q := ⟨fun r => P.holds r ∧ Q.holds r, fun h a => ⟨P.grow h a.1, Q.grow h a.2⟩⟩
  or P Q := ⟨fun r => P.holds r ∨ Q.holds r, fun h a => Or.imp (P.grow h) (Q.grow h) a⟩
  imp P Q := up fun r => ∀ s : Good R, Extends r.val s.val → P.holds s → Q.holds s
  sForall S := ⟨fun r => ∀ p, S p → p.holds r, fun h a p e => p.grow h (a p e)⟩
  sExists S := ⟨fun r => ∃ p, S p ∧ p.holds r,
    fun h => fun ⟨p, e, a⟩ => ⟨p, e, p.grow h a⟩⟩
  sep := Assertion.sep
  wand := Assertion.wand
  persistently := Assertion.persist
  later := id

private theorem discrete₂ (f : Assertion R → Assertion R → Assertion R) :
    OFE.NonExpansive₂ f :=
  ⟨by
    intro n x y h a b k
    change x = y at h
    change a = b at k
    change f x a = f y b
    rw [h,k]⟩

theorem ext {P Q : Assertion R} (h : P ⊣⊢ Q) : P = Q := by
  have e : P.holds = Q.holds := funext fun r => propext ⟨h.mp r, h.mpr r⟩
  cases P
  cases Q
  cases e
  rfl

instance bi : BI (Assertion R) where
  entails_refl := fun _ h => h
  entails_trans := fun f g r h => g r (f r h)
  equiv_iff := ⟨by rintro rfl; exact ⟨fun _ h => h, fun _ h => h⟩, ext⟩
  and_ne := discrete₂ _
  or_ne := discrete₂ _
  imp_ne := discrete₂ _
  sForall_ne h := congrArg _ (liftRel_eq.mp h)
  sExists_ne h := congrArg _ (liftRel_eq.mp h)
  sep_ne := discrete₂ _
  wand_ne := discrete₂ _
  persistently_ne := ⟨fun {_ _ _} h => congrArg Assertion.persist h⟩
  later_ne := ⟨fun {_ _ _} h => h⟩
  pure_intro := fun h _ _ => h
  pure_elim' := fun f r h => f h r trivial
  and_elim_l := fun _ h => h.1
  and_elim_r := fun _ h => h.2
  and_intro := fun f g r h => ⟨f r h, g r h⟩
  or_intro_l := fun _ h => Or.inl h
  or_intro_r := fun _ h => Or.inr h
  or_elim := fun f g r h => Or.elim h (f r) (g r)
  imp_intro := fun {P _ _} f r h =>
    ⟨r, extends_refl _, fun s hs a => f s ⟨P.grow hs h, a⟩⟩
  imp_elim := by
    intro P Q T f r h
    obtain ⟨_, e, u⟩ := f r h.1
    exact u r e h.2
  sForall_intro := fun f r h p e => f p e r h
  sForall_elim := fun h _ a => a _ h
  sExists_intro := fun h _ a => ⟨_,h,a⟩
  sExists_elim := by rintro _ _ f r ⟨p,h,hp⟩; exact f p h r hp
  sep_mono := by
    rintro _ _ _ _ f g _ ⟨a,b,e,p,q⟩
    exact ⟨a,b,e,f _ p,g _ q⟩
  emp_sep := by sorry -- GAP B1
  sep_symm := by
    rintro _ _ _ ⟨a,b,e,p,q⟩
    exact ⟨b,a,by rw [RA.comm]; exact e,q,p⟩
  sep_assoc_l := by sorry -- GAP B2
  wand_intro := by sorry -- GAP B3
  wand_elim := by sorry -- GAP B4
  persistently_mono := fun h r => h (coreOf r)
  persistently_idem_2 := by sorry -- GAP B5
  persistently_emp_2 := fun _ h => h
  persistently_and_2 := fun _ h => h
  persistently_absorb_l := by sorry -- GAP B6
  persistently_and_l := fun r h => ⟨coreOf r,r,by
    change Extends (RA.op (RA.core r.val) r.val) r.val
    rw [RA.core_left]
    exact extends_refl _,h.1,h.2⟩
  later_mono := fun h => h
  later_intro := fun _ h => h
  later_sForall_2 := by
    intro Φ r h p hp
    obtain ⟨_,e,u⟩ := h _ ⟨p,rfl⟩
    exact u r e hp
  later_sExists_false := by
    rintro _ _ ⟨p,h,hp⟩
    exact Or.inr ⟨_,⟨p,rfl⟩,h,hp⟩
  later_sep := ⟨fun _ h => h, fun _ h => h⟩
  later_persistently := ⟨fun _ h => h, fun _ h => h⟩
  later_false_em := fun r h => Or.inr ⟨r,extends_refl _,fun _ _ a => False.elim a⟩

instance affine : BIAffine (Assertion R) := ⟨fun _ => ⟨fun _ _ => trivial⟩⟩

instance persistAll : BIPersistentlyForall (Assertion R) where
  persistently_sForall_2 := by
    intro Φ r h p hp
    obtain ⟨_,e,u⟩ := h _ ⟨p,rfl⟩
    exact u r e hp

instance persistEx : BIPersistentlyExist (Assertion R) where
  persistently_sExists_1 := by
    rintro _ _ ⟨p,h,hp⟩
    exact ⟨_,⟨p,rfl⟩,h,hp⟩

instance basic : BIUpdate (Assertion R) where
  bupd := update
  bupd_ne := ⟨fun {_ _ _} h => congrArg update h⟩
  intro := fun r h => ⟨r, extends_refl _, fun _ v => ⟨r,v,h⟩⟩
  mono := by
    rintro _ _ h _ ⟨r, e, a⟩
    refine ⟨r,e,fun f hf => ?_⟩
    obtain ⟨s, hs, p⟩ := a f hf
    exact ⟨s,hs,h s p⟩
  trans := by sorry -- GAP B7
  frame_right := by sorry -- GAP B8

end LaterFree.Assertion
