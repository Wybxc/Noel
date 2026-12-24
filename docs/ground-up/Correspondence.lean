import Noel.Vault.Storage
import Noel.Canon.Hypotheses
import Noel.Program.Atomic
import Noel.HeapLang

/- Verification note for Noel from the Ground Up.
   Each statement spells out a displayed formula in the library's BI notation.
   The article's sections on storage, execution, recursion and atomic updates
   use these formulas without the corresponding Lean abbreviations. -/

/- In the slot example the two triples hold at the smaller mask F.
   They hold uniformly under any hypotheses, in particular for closed WP. -/
namespace Noel.HeapLang.Paper
open Jingle.BI Jingle.Std Carol
open scoped Carol.Local

variable [m : Model] (a f : Val)

section
variable [p : Program] [LogicFor (world p.code)] (F : CoPset)

theorem occupied (P : PropH) :
    emp ⊢ { a ↦ f ∗ P } (Expr.cas a f .unit) @ F { r => ⌜r = f⌝ ∗ a ↦ Val.unit ∗ P } := by
  iintro _
  imodintro
  iintro ⟨Ha, HP⟩
  wp_cas Ha
  isimp only [ite_true] at Ha
  iframe
  ipureintro
  rfl

theorem vacant (ne : f ≠ .unit) :
    emp ⊢ { a ↦ Val.unit } (Expr.cas a f .unit) @ F { r => ⌜r = .unit⌝ ∗ a ↦ Val.unit } := by
  iintro _
  imodintro
  iintro Ha
  wp_cas_fail Ha with ne.symm
  iframe
  ipureintro
  rfl

end

/-- Closing uses the empty disjunct in both cases. Take R to be P or emp. -/
theorem putBack (P R : PropH) :
    a ↦ Val.unit ∗ R ⊢ ((a ↦ f ∗ P) ∨ a ↦ Val.unit) ∗ R := by
  iintro ⟨Ha, HR⟩
  isplitr [HR]
  · iright
    iexact Ha
  iexact HR

#print axioms occupied
#print axioms vacant
#print axioms putBack

/- Continuation forms used by the HeapLang figure. Rules for primitives
are proved at total correctness and hence also yield partial correctness.
A closure body or a child may itself diverge, so we check both modes. -/
section Primitives
variable [p : Program] (E : CoPset) (v u : Val) (q : Rat) (Φ : Val → PropH)

theorem heap_alloc :
    closed (world p.code) =>
      (∀ l, l ↦ v -∗ Φ l) ⊢ TWP (Expr.alloc v) @ E { r => Φ r } := by
  wp_closed
  iintro H
  wp_alloc l as Hl
  iapply H
  iexact Hl

theorem heap_load :
    closed (world p.code) =>
      a ↦{q} v ∗ (a ↦{q} v -∗ Φ v) ⊢ TWP (Expr.load a) @ E { r => Φ r } := by
  wp_closed
  iintro ⟨Ha,H⟩
  wp_load Ha
  iapply H
  iexact Ha

theorem heap_store :
    closed (world p.code) =>
      a ↦ v ∗ (a ↦ u -∗ Φ .unit) ⊢ TWP (Expr.store a u) @ E { r => Φ r } := by
  wp_closed
  iintro ⟨Ha,H⟩
  wp_store Ha
  iapply H
  iexact Ha

theorem heap_free :
    closed (world p.code) =>
      a ↦ v ∗ Φ .unit ⊢ TWP (Expr.free a) @ E { r => Φ r } := by
  wp_closed
  iintro ⟨Ha,H⟩
  wp_free Ha
  iexact H

theorem heap_cas_suc :
    closed (world p.code) =>
      a ↦ v ∗ (a ↦ u -∗ Φ v) ⊢ TWP (Expr.cas a v u) @ E { r => Φ r } := by
  wp_closed
  iintro ⟨Ha,H⟩
  wp_cas Ha
  isimp only [ite_true] at Ha
  iapply H
  iexact Ha

theorem heap_cas_fail (w : Val) (ne : v ≠ w) :
    closed (world p.code) =>
      a ↦{q} v ∗ (a ↦{q} v -∗ Φ v) ⊢ TWP (Expr.cas a w u) @ E { r => Φ r } := by
  wp_closed
  iintro ⟨Ha,H⟩
  wp_cas_fail Ha with ne
  iapply H
  iexact Ha

variable (e : Expr)

theorem heap_call (k : Nat) (z x : Val) (step : p.code k z x = some e) :
    closed (world p.code) =>
      WP e @ E { r => Φ r } ⊢ WP (Expr.call (.closure k z) x) @ E { r => Φ r } :=
  wp_pure_step (world p.code) (entry step)

theorem heap_call_total (k : Nat) (z x : Val) (step : p.code k z x = some e) :
    closed (world p.code) =>
      TWP e @ E { r => Φ r } ⊢ TWP (Expr.call (.closure k z) x) @ E { r => Φ r } :=
  twp_pure_step (world p.code) (entry step)

theorem heap_fork :
    closed (world p.code) =>
      WP e { emp } ∗ Φ .unit ⊢ WP (Expr.fork e) @ E { r => Φ r } := by
  wp_closed
  iintro ⟨He,H⟩
  wp_fork He
  iexact H

theorem heap_fork_total :
    closed (world p.code) =>
      TWP e { emp } ∗ Φ .unit ⊢ TWP (Expr.fork e) @ E { r => Φ r } := by
  wp_closed
  iintro ⟨He,H⟩
  wp_fork He
  iexact H

#print axioms heap_alloc
#print axioms heap_load
#print axioms heap_store
#print axioms heap_free
#print axioms heap_cas_suc
#print axioms heap_cas_fail
#print axioms heap_call
#print axioms heap_call_total
#print axioms heap_fork
#print axioms heap_fork_total
end Primitives

end Noel.HeapLang.Paper

namespace Noel.Paper
open Jingle.Std Connectives MaskedUpdate Vault Canon
open scoped Noel.Logic

section Storage
variable {s : Ghost.Signature} (P H : iProp s)

theorem conversion (c : Formula s) :
    codec P c = box ((P -∗ₙ denote c) ∧ₙ (denote c -∗ₙ P)) := rfl

theorem supported : Storable P H ↔
    (H ⊢ₙ someOf fun c : Formula s => box ((P -∗ₙ denote c) ∧ₙ (denote c -∗ₙ P))) :=
  ⟨fun h => h.choose, fun h => ⟨h⟩⟩

/-- Installation has exactly one more premise than representability. -/
theorem packed :
    (H ⊢ₙ someOf fun c => codec P c ∗ₙ denote c) ↔ Storable P H ∧ (H ⊢ₙ P) := by
  constructor
  · intro h
    constructor
    · exact ⟨Complete.trans h (BI.exists_elim fun c =>
        BI.exists_intro_trans c BI.sep_elim_left)⟩
    · refine Complete.trans h (BI.exists_elim fun c => ?_)
      exact BI.wand_elim (Complete.trans BI.intuitionistically_elim BI.and_elim_r)
  · rintro ⟨hs, init⟩
    exact @pack s P H hs init

end Storage

variable {A : Type} [BI A]

/-- A valid spatial implication is equivalent to an entailment. -/
theorem validWand (P Q : A) : (emp ⊢ₙ P -∗ₙ Q) ↔ (P ⊢ₙ Q) :=
  ⟨fun h => Complete.trans BI.emp_sep.mpr (BI.wand_elim h),
   fun h => BI.wand_intro (Complete.trans BI.emp_sep.mp h)⟩

/-- At top level a triple may be boxed without strengthening the theorem. -/
theorem validBoxWand [Persistence A] (P Q : A) : (emp ⊢ₙ box (P -∗ₙ Q)) ↔ (P ⊢ₙ Q) :=
  ⟨fun h => (validWand P Q).mp (Complete.trans h BI.intuitionistically_elim),
   fun h => Complete.trans BI.intuitionistically_emp.mpr
     (BI.intuitionistically_mono ((validWand P Q).mpr h))⟩

variable {L : Language} [MaskedUpdate A] (w : World L A)

theorem step (X : Family L A) (q : Query L A) :
    stepWP w X q = match L.toVal q.expr with
    | some v => shift q.mask q.mask (q.post v)
    | none => all fun s => w.state s -∗ₙ shift q.mask ∅ (
        Connectives.pure (L.Reducible q.expr s) ∧ₙ
        all fun e' => all fun s' => all fun fs =>
          Connectives.pure (L.step q.expr s e' s' fs) →ₙ shift ∅ q.mask
             (w.state s' ∗ₙ X ⟨q.mask, e', q.post⟩ ∗ₙ
               fs.foldr (fun a tail => X ⟨⊤, a, w.forkPost⟩ ∗ₙ tail) emp)) := by
  unfold stepWP children
  rfl

theorem opened (h : Hypotheses w) :
    h.family = FP.least (fun X q => h.assumptions q ∨ₙ rules w X q) :=
  h.family_eq

theorem completed (E : CoPset) (e : L.Expr) (Φ : L.Val → A) :
    FP.least (fun X q => Connectives.pure False ∨ₙ rules w X q) ⟨E, e, Φ⟩ = wp w E e Φ :=
  congrFun (emptyClosure w) ⟨E, e, Φ⟩

section Sequencing
variable (E : CoPset) (e : L.Expr) (P Q : L.Val → A)
variable (K : L.Expr → L.Expr) (ctx : L.IsCtx K)
include ctx

theorem wp_cut :
    wp w E e P ∗ₙ (all fun v => P v -∗ₙ wp w E (K (L.ofVal v)) Q) ⊢ₙ wp w E (K e) Q :=
  Complete.trans (wp_wand w) (wp_bind w ctx)

theorem twp_cut :
    twp w E e P ∗ₙ (all fun v => P v -∗ₙ twp w E (K (L.ofVal v)) Q) ⊢ₙ twp w E (K e) Q :=
  Complete.trans (twp_wand w) (twp_bind w ctx)
end Sequencing

theorem open_assume (h : Hypotheses w) (q : Query L A) :
    h.assumptions q ⊢ₙ h.family q := by
  rw [h.family_eq]
  exact seed_le (rulesOK w).mono _ q

#print axioms wp_cut
#print axioms twp_cut
#print axioms open_assume

section AtomicUpdates
open Atomic
variable {I O : Type} (E F : CoPset) (α : I → A) (β Φ : I → O → A)

theorem auIntro (R : A)
    (h : R ⊢ₙ shift E F (someOf fun x => α x ∗ₙ
       ((α x -∗ₙ shift F E R) ∧ₙ (all fun y => β x y -∗ₙ shift F E (Φ x y))))) :
    R ⊢ₙ Atomic.update E F α β Φ :=
  Atomic.introduce E F α β Φ h

theorem auOpen :
    Atomic.update E F α β Φ ⊣⊢ₙ shift E F (someOf fun x => α x ∗ₙ
       ((α x -∗ₙ shift F E (Atomic.update E F α β Φ)) ∧ₙ
        (all fun y => β x y -∗ₙ shift F E (Φ x y)))) :=
  ⟨open_update E F α β Φ, close_update E F α β Φ⟩

/-- Keep the masks and the closed WP fixed when moving the postcondition
quantifier and the implication into BI. -/
theorem atomicAsAssertion (e : L.Expr) (ret : I → O → L.Val) :
    (emp ⊢ₙ Atomic.Triple w E F e α β ret) ↔
      ∀ Q : L.Val → A, Atomic.update E F α β (fun x y => Q (ret x y)) ⊢ₙ wp w E e Q :=
  Atomic.Triple.valid_iff

end AtomicUpdates

#print axioms conversion
#print axioms supported
#print axioms packed
#print axioms validWand
#print axioms validBoxWand
#print axioms step
#print axioms opened
#print axioms completed
#print axioms auIntro
#print axioms auOpen
#print axioms atomicAsAssertion

end Noel.Paper
