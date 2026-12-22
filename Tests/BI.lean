import Iris.ProofMode
import Iris.BI.WeakestPre
import Iris.BI.Lib.Atomic

namespace Noel.Tests.BI
open Iris Iris.BI

-- BI over a single state, only to check the adapter boundary.
structure One where
  holds : Prop

instance : COFE One := COFE.ofDiscrete One
instance : BIBase One where
  Entails p q := p.holds → q.holds
  emp := ⟨True⟩
  pure p := ⟨p⟩
  and p q := ⟨p.holds ∧ q.holds⟩
  or p q := ⟨p.holds ∨ q.holds⟩
  imp p q := ⟨p.holds → q.holds⟩
  sForall S := ⟨∀ p, S p → p.holds⟩
  sExists S := ⟨∃ p, S p ∧ p.holds⟩
  sep p q := ⟨p.holds ∧ q.holds⟩
  wand p q := ⟨p.holds → q.holds⟩
  persistently p := p
  later p := p

theorem eqOne (p q : One) (h : p.holds ↔ q.holds) : p = q := by
  cases p; cases q; exact congrArg One.mk (propext h)

instance : BI One := BI.ofPersistentlyDiscrete
  (entails_refl := fun h => h)
  (entails_trans := fun f g h => g (f h))
  (equiv_iff := ⟨by rintro rfl; exact ⟨id, id⟩, fun h => eqOne _ _ ⟨h.mp, h.mpr⟩⟩)
  (pure_intro := fun h _ => h)
  (pure_elim' := fun f h => f h trivial)
  (and_elim_l := And.left) (and_elim_r := And.right)
  (and_intro := fun f g h => ⟨f h,g h⟩)
  (or_intro_l := Or.inl) (or_intro_r := Or.inr) (or_elim := fun f g h => Or.elim h f g)
  (imp_intro := fun f h h' => f ⟨h,h'⟩) (imp_elim := fun f h => f h.1 h.2)
  (sForall_intro := fun f h p hp => f p hp h) (sForall_elim := fun h a => a _ h)
  (sExists_intro := fun h a => ⟨_,h,a⟩)
  (sExists_elim := by rintro _ _ f ⟨p,h,hp⟩; exact f p h hp)
  (sep_mono := fun f g h => ⟨f h.1,g h.2⟩)
  (emp_sep := ⟨And.right, fun h => ⟨trivial,h⟩⟩)
  (sep_symm := fun h => ⟨h.2,h.1⟩) (sep_assoc_l := fun h => ⟨h.1.1,h.1.2,h.2⟩)
  (wand_intro := fun f h h' => f ⟨h,h'⟩) (wand_elim := fun f h => f h.1 h.2)
  (later_mono := fun h => h) (later_intro := id)
  (later_sForall_2 := fun h p hp => h _ ⟨p,rfl⟩ hp)
  (later_sExists_false := by rintro _ ⟨p,h,hp⟩; exact Or.inr ⟨_,⟨p,rfl⟩,h,hp⟩)
  (later_sep := ⟨id,id⟩) (later_persistently := ⟨id,id⟩)
  (later_false_em := fun h => Or.inr (fun _ => h))
  (discrete := fun h => h)
  (persistently_eq := fun _ => eqOne _ _ ⟨fun h _ => h, fun h => h trivial⟩)

example (P Q : One) : P ∗ Q ⊢ Q ∗ P := by
  iintro ⟨HP, HQ⟩
  fail_if_success iloeb as IH
  iframe

theorem noLoeb : ¬ BILoeb One := by
  intro h
  exact h.loeb_weak (P := ⟨False⟩) (fun h => h) trivial

#print axioms noLoeb
end Noel.Tests.BI
