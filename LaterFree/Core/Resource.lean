/-! Discrete unital resources. This module deliberately has no Iris imports. -/
namespace LaterFree

class RA (R : Type) where
  unit : R
  op : R → R → R
  valid : R → Prop
  core : R → R
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  comm : ∀ a b, op a b = op b a
  unit_r : ∀ a, op a unit = a
  unit_ok : valid unit
  valid_left : ∀ {a b}, valid (op a b) → valid a
  core_left : ∀ a, op (core a) a = a
  core_idem : ∀ a, core (core a) = core a
  core_mono : ∀ a b, ∃ z, op (core a) z = core (op a b)

variable {R : Type} [RA R]
open RA

def Extends (a b : R) : Prop := ∃ f, op a f = b

theorem extends_refl (a : R) : Extends a a := ⟨unit, unit_r a⟩

theorem extends_trans {a b c : R} (h : Extends a b) (k : Extends b c) :
    Extends a c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := k
  exact ⟨op x y, (assoc a x y).symm⟩

abbrev Good (R : Type) [RA R] := { r : R // valid r }

def coreOf (r : Good R) : Good R :=
  ⟨core r.val, valid_left (b := r.val) (by rw [core_left]; exact r.property)⟩

structure Assertion (R : Type) [RA R] where
  holds : Good R → Prop
  grow : ∀ {r s : Good R}, Extends r.val s.val → holds r → holds s

namespace Assertion

def up (p : Good R → Prop) : Assertion R where
  holds r := ∃ a : Good R, Extends a.val r.val ∧ p a
  grow h := fun ⟨a, ha, hp⟩ => ⟨a, extends_trans ha h, hp⟩

def own (a : R) : Assertion R where
  holds r := Extends a r.val
  grow h ha := extends_trans ha h

def sep (P Q : Assertion R) : Assertion R where
  holds r := ∃ a b : Good R, Extends (op a.val b.val) r.val ∧ P.holds a ∧ Q.holds b
  grow h := fun ⟨a, b, hab, hp, hq⟩ => ⟨a, b, extends_trans hab h, hp, hq⟩

def wand (P Q : Assertion R) : Assertion R :=
  up fun r => ∀ a b : Good R, Extends (op r.val a.val) b.val → P.holds a → Q.holds b

def persist (P : Assertion R) : Assertion R where
  holds r := P.holds (coreOf r)
  grow := by
    intro r s h hp
    apply P.grow _ hp
    change Extends (core r.val) (core s.val)
    obtain ⟨z, hz⟩ := h
    rw [← hz]
    exact core_mono r.val z

def update (P : Assertion R) : Assertion R :=
  up fun r => ∀ f : R, valid (op r.val f) → ∃ t : Good R, valid (op t.val f) ∧ P.holds t

end Assertion
end LaterFree
