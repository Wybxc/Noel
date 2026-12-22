import Noel.Ghost.Bank
import Noel.Core.Fiber

/-! Changing the resource algebra changes the carrier of assertions.
Restriction tests a larger assertion on embedded resources. Its left
adjoint adds arbitrary compatible frames to embedded witnesses. -/
namespace Noel.Ghost
open RA BasicUpdate
open scoped Noel.Logic

namespace SubG
variable {X Y Z : Type} [RA X] [RA Y] [RA Z] (p : SubG X Y)

def embed (a : Good X) : Good Y := ⟨p.put a.val, (p.valid_iff _).mpr a.property⟩

theorem put_extends {x y : X} (h : Extends x y) : Extends (p.put x) (p.put y) := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨p.put f, (p.put_op _ _).symm⟩

def restrict (Q : Assertion Y) : Assertion X where
  holds a := Q.holds (p.embed a)
  grow h := Q.grow (p.put_extends h)

def push (P : Assertion X) : Assertion Y where
  holds r := ∃ a : Good X, Extends (p.put a.val) r.val ∧ P.holds a
  grow h := fun ⟨a,e,hP⟩ => ⟨a,extends_trans e h,hP⟩

theorem adjunction (P : Assertion X) (Q : Assertion Y) :
    (p.push P ⊢ₙ Q) ↔ (P ⊢ₙ p.restrict Q) :=
  ⟨fun h a hP => h (p.embed a) ⟨a,extends_refl _,hP⟩,
   fun h _ ⟨a,e,hP⟩ => Q.grow e (h a hP)⟩

theorem push_mono {P Q : Assertion X} (h : P ⊢ₙ Q) : p.push P ⊢ₙ p.push Q :=
  fun _ ⟨a,e,hP⟩ => ⟨a,e,h a hP⟩

theorem push_id (P : Assertion X) : (refl X).push P = P :=
  Complete.antisymm ((adjunction _ _ _).mpr Complete.refl)
    (fun a h => ⟨a,extends_refl _,h⟩)

theorem push_comp (q : SubG Y Z) (P : Assertion X) :
    (p.thenInto q).push P = q.push (p.push P) := by
  apply Complete.antisymm
  · exact fun _ ⟨a,e,h⟩ => ⟨p.embed a,e,a,extends_refl _,h⟩
  · exact fun _ ⟨_,e,a,f,h⟩ => ⟨a,extends_trans (q.put_extends f) e,h⟩

theorem push_own (x : X) : p.push (Assertion.own x) = Assertion.own (p.put x) := by
  apply Complete.antisymm
  · exact fun _ ⟨_,e,h⟩ => extends_trans (p.put_extends h) e
  · rintro r h
    have hx : valid (p.put x) := by
      obtain ⟨f,hf⟩ := h
      exact valid_left (b := f) (hf.symm ▸ r.property : valid (op (p.put x) f))
    exact ⟨⟨x,(p.valid_iff _).mp hx⟩,h,extends_refl _⟩

theorem push_sep (P Q : Assertion X) :
    p.push (P ∗ₙ Q) = (p.push P ∗ₙ p.push Q) := by
  apply Complete.antisymm
  · rintro r ⟨a,e,x,y,g,hP,hQ⟩
    refine ⟨p.embed x,p.embed y,?_,⟨x,extends_refl _,hP⟩,⟨y,extends_refl _,hQ⟩⟩
    change Extends (op (p.put x.val) (p.put y.val)) _
    rw [← p.put_op]
    exact extends_trans (p.put_extends g) e
  · rintro r ⟨a,b,e,⟨x,⟨f,hf⟩,hP⟩,⟨y,⟨g,hg⟩,hQ⟩⟩
    have h : Extends (p.put (op x.val y.val)) r.val := by
      refine extends_trans ⟨op f g,?_⟩ e
      rw [p.put_op,assoc,← assoc (p.put y.val),comm (p.put y.val) f,assoc f,← assoc,hf,hg]
    have hv : valid (op x.val y.val) := by
      obtain ⟨z,hz⟩ := h
      apply (p.valid_iff _).mp
      apply valid_left (b := z)
      rw [hz]
      exact r.property
    exact ⟨⟨_,hv⟩,h,x,y,extends_refl _,hP,hQ⟩

/-- A small update must work against the projection of the entire large frame. -/
theorem push_update (P : Assertion X) : p.push (upd P) ⊢ₙ upd (p.push P) := by
  rintro r ⟨_,e,a,g,h⟩
  refine ⟨p.embed a,extends_trans (p.put_extends g) e,fun f hf => ?_⟩
  obtain ⟨vf,hx⟩ := (p.frame _ f).mp hf
  obtain ⟨b,hb,hP⟩ := h (p.get f) hx
  exact ⟨p.embed b,(p.frame _ _).mpr ⟨vf,hb⟩,b,extends_refl _,hP⟩

/-- Reindexing ordinary variables commutes with this change of carrier. -/
theorem push_pull {Γ Δ : Type} (f : Δ → Γ) (P : Fiber.Pred Γ (Assertion X)) :
    Fiber.pull f (p.push ∘ P) = p.push ∘ Fiber.pull f P := rfl

end SubG

theorem Bank.single_change {M : Type} [RA M] (i : Nat) {x y : M} (change : Changes x y) :
    Changes (Bank.single i x) (Bank.single i y) := by
  intro f hf
  have hv : valid f := valid_left (by rw [comm]; exact hf)
  apply (Bank.join_at hv).mpr
  have h := (Bank.join_at hv).mp hf
  revert h
  cases f.lookup i with
  | none =>
    change valid x → valid y
    simpa only [unit_r] using change unit
  | some z => exact change z

theorem Changes.own {M : Type} [RA M] {x y : M} (h : Changes x y) :
    Assertion.own x ⊢ₙ upd (Assertion.own y) := by
  rintro r ⟨g,hg⟩
  have hx : valid x := valid_left (b := g) (hg.symm ▸ r.property : valid (op x g))
  exact ⟨⟨x,hx⟩,⟨g,hg⟩,fun f hf => ⟨⟨y,valid_left (h f hf)⟩,h f hf,extends_refl _⟩⟩

end Noel.Ghost
