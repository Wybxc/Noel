import Noel.Core.BI

/-! Proof rules for the concrete assertion model in "Noel from the Ground Up".
Rule names use underscores in Lean and hyphens in the paper. In this affine
model, emp and pure True coincide. The two quantifier rules for the box use
the concrete interpretation at the core of a valid resource. -/

namespace Noel.Paper.Base

open Noel.Assertion RA BasicUpdate
open scoped Noel.Logic

variable {M : Type} [RA M] {P Q R S : Assertion M} {a b : M} {T : Type}

local notation "⌜" φ "⌝" => (Connectives.pure φ : Assertion M)

theorem eq_refl (x : T) : ⌜True⌝ ⊢ₙ ⌜x = x⌝ := fun _ _ => rfl

theorem eq_subst (x y : T) (Φ : T → Assertion M) :
    ⌜x = y⌝ ⊢ₙ (Φ x →ₙ Φ y) := by
  rintro r (e : x = y)
  subst y
  exact ⟨r, extends_refl _, fun _ _ h => h⟩

theorem sep_unit : Connectives.emp ∗ₙ P ⊣⊢ₙ P := BI.emp_sep
theorem sep_comm : P ∗ₙ Q ⊢ₙ Q ∗ₙ P := BI.sep_symm
theorem sep_assoc : (P ∗ₙ Q) ∗ₙ R ⊢ₙ P ∗ₙ Q ∗ₙ R := BI.sep_assoc_l
theorem sep_mono (f : P ⊢ₙ Q) (g : R ⊢ₙ S) : P ∗ₙ R ⊢ₙ Q ∗ₙ S := BI.sep_mono f g
theorem wand_intro (h : P ∗ₙ Q ⊢ₙ R) : P ⊢ₙ Q -∗ₙ R := BI.wand_adj.mp h
theorem wand_elim (h : P ⊢ₙ Q -∗ₙ R) : P ∗ₙ Q ⊢ₙ R := BI.wand_adj.mpr h

private theorem valid_below {x y : M} (inc : Extends x y) (v : valid y) : valid x := by
  obtain ⟨_, rfl⟩ := inc
  exact valid_left v

theorem own_op : own a ∗ₙ own b ⊣⊢ₙ own (op a b) := by
  constructor
  · rintro r ⟨s, t, e, ⟨i, x⟩, ⟨j, y⟩⟩
    apply extends_trans _ e
    refine ⟨op i j, ?_⟩
    rw [← x, ← y, RA.assoc, RA.assoc, ← RA.assoc b, RA.comm b i, RA.assoc]
  · intro r h
    have v := valid_below h r.property
    have u := v
    rw [RA.comm] at u
    exact ⟨⟨a, valid_left v⟩, ⟨b, valid_left u⟩, h, extends_refl _, extends_refl _⟩

theorem own_unit : ⌜True⌝ ⊢ₙ own (unit : M) :=
  fun r _ => ⟨r.val, (RA.comm _ _).trans (unit_r _)⟩

theorem own_core : own a ⊢ₙ box (own (core a)) := by
  rintro r ⟨f, h⟩
  refine ⟨trivial, ?_⟩
  change Extends (core a) (core r.val)
  rw [← h]
  exact core_mono _ _

theorem own_valid : own a ⊢ₙ ⌜valid a⌝ := fun r h => valid_below h r.property
theorem valid_op : ⌜valid (op a b)⌝ ⊢ₙ ⌜valid a⌝ := fun _ h => valid_left h
theorem valid_persist : ⌜valid a⌝ ⊢ₙ box ⌜valid a⌝ := fun _ h => ⟨trivial, h⟩

theorem upd_mono (h : P ⊢ₙ Q) : upd P ⊢ₙ upd Q := BasicUpdate.mono h
theorem upd_intro : P ⊢ₙ upd P := BasicUpdate.intro
theorem upd_trans : upd (upd P) ⊢ₙ upd P := BasicUpdate.trans
theorem upd_frame : Q ∗ₙ upd P ⊢ₙ upd (Q ∗ₙ P) :=
  Complete.trans BI.sep_symm (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.sep_symm))

theorem upd_own (B : M → Prop) (h : ∀ f, valid (op a f) → ∃ b, B b ∧ valid (op b f)) :
    own a ⊢ₙ upd (someOf fun b => ⌜B b⌝ ∧ₙ own b) := by
  rintro r ⟨c, e⟩
  refine ⟨r, extends_refl _, ?_⟩
  intro f ok
  rw [← e, RA.comm a, RA.assoc, RA.comm c] at ok
  obtain ⟨b, p, v⟩ := h f (valid_left ok)
  exact ⟨⟨b, valid_left v⟩, v, _, ⟨b, rfl⟩, p, extends_refl _⟩

theorem box_mono (h : P ⊢ₙ Q) : box P ⊢ₙ box Q := BI.intuitionistically_mono h
theorem box_intro (h : box P ⊢ₙ Q) : box P ⊢ₙ box Q :=
  BI.intuitionistically_intro_intuitionistically h
theorem box_idem : box P ⊢ₙ box (box P) := BI.intuitionistically_idem.mpr
theorem box_elim : box P ⊢ₙ P := BI.intuitionistically_elim

theorem box_split : box P ∧ₙ Q ⊢ₙ box P ∗ₙ Q := by
  intro r h
  exact ⟨coreOf r, r, ⟨unit, (unit_r _).trans (core_left r.val)⟩, box_idem r h.1 |>.2, h.2⟩

theorem box_forall (Φ : T → Assertion M) : (all fun x => box (Φ x)) ⊢ₙ box (all Φ) := by
  intro r h
  refine ⟨trivial, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (h _ ⟨x, rfl⟩).2

theorem box_exists (Φ : T → Assertion M) : box (someOf Φ) ⊢ₙ someOf fun x => box (Φ x) := by
  rintro _ ⟨_, _, ⟨x, rfl⟩, h⟩
  exact ⟨_, ⟨x, rfl⟩, trivial, h⟩

#print axioms eq_refl
#print axioms eq_subst
#print axioms sep_unit
#print axioms sep_comm
#print axioms sep_assoc
#print axioms sep_mono
#print axioms wand_intro
#print axioms wand_elim
#print axioms own_op
#print axioms own_unit
#print axioms own_core
#print axioms own_valid
#print axioms valid_op
#print axioms valid_persist
#print axioms upd_mono
#print axioms upd_intro
#print axioms upd_trans
#print axioms upd_frame
#print axioms upd_own
#print axioms box_mono
#print axioms box_intro
#print axioms box_idem
#print axioms box_elim
#print axioms box_split
#print axioms box_forall
#print axioms box_exists

end Noel.Paper.Base
