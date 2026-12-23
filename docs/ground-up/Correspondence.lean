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
  iintro _ ⟨Ha, HP⟩
  wp_cas Ha
  isimp only [ite_true] at Ha
  iframe
  ipureintro
  rfl

theorem vacant (ne : f ≠ .unit) :
    emp ⊢ { a ↦ Val.unit } (Expr.cas a f .unit) @ F { r => ⌜r = .unit⌝ ∗ a ↦ Val.unit } := by
  iintro _ Ha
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
end Storage

variable {L : Language} {A : Type} [BI A] [MaskedUpdate A] (w : World L A)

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
end AtomicUpdates

#print axioms conversion
#print axioms supported
#print axioms step
#print axioms opened
#print axioms completed
#print axioms auIntro
#print axioms auOpen

end Noel.Paper
