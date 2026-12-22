import Tests.Modularity.Uniform
import Noel.Ghost.Transport
import Noel.Vault.Signature

/-! Distinguish changing free variables, extending a resource algebra,
selecting an emitter and changing recursive assumptions. -/
namespace Noel.Tests.LibraryFiber
open Fiber RA Ghost Canon Iris.Std
open scoped Noel.Logic

section Ordinary
variable {Γ Δ I A : Type} [BI A]

/-- The independent-parameter comparison for both μ and ν. -/
theorem slices (k : FP.Kind) (F : Γ → (I → A) → I → A) (h : ∀ x, FP.Mono (F x)) :
    FP.solve k (FP.over F) = fun z => FP.solve k (F z.1) z.2 :=
  funext fun z => congrFun (FP.over_at k h z.1) z.2

example (k : FP.Kind) (F : Γ → (I → A) → I → A) (f : Δ → Γ) :
    pull (extend f) (fun z => FP.solve k (F z.1) z.2) =
      fun z => FP.solve k ((F ∘ f) z.1) z.2 := rfl

variable {L : Language} [MaskedUpdate A] (w : World L A)
variable (s : Γ → Stage w) (E : Γ → CoPset) (e : Γ → L.Expr)
variable (P Q : Pred (Γ × L.Val) A)

theorem select (f : Δ → Γ) :
    pull f (fun x => (s x).run (E x) (e x) (fun v => P (x,v))) =
      fun y => (s (f y)).run (E (f y)) (e (f y)) (fun v => P (f y,v)) :=
  (Stage.lifting w).subst f (fun x => (s x,E x,e x)) P

theorem linear (R : Γ → A) (h : ∀ x v, P (x,v) ∗ₙ R x ⊢ₙ Q (x,v)) :
    (fun x => (s x).run (E x) (e x) (fun v => P (x,v))) ∗ₙ R ⊢ₙ
      fun x => (s x).run (E x) (e x) (fun v => Q (x,v)) :=
  (Stage.lifting w).transport (fun x => (s x,E x,e x)) (P := P) (Q := Q) (R := R)
    (fun z => h z.1 z.2)

end Ordinary

section Resources
/-- A harmless idempotent resource. Every frame is valid. -/
local instance : RA Bool where
  unit := false
  op := Bool.or
  valid _ := True
  core := id
  assoc := Bool.or_assoc
  comm := Bool.or_comm
  unit_r _ := Bool.or_false _
  unit_ok := trivial
  valid_left _ := trivial
  core_left := Bool.or_self
  core_idem _ := rfl
  core_mono _ b := ⟨b,rfl⟩

/-- A lawful retraction for validity that forgets the left bit when
the right bit is raised. -/
def forgetful : SubG Bool (Bool ⊗ᵍ Bool) where
  put b := ⟨b,false⟩
  get a := if a.right then false else a.left
  get_put _ := rfl
  put_unit := rfl
  put_op _ _ := rfl
  put_core _ := rfl
  get_valid _ _ := trivial
  frame _ _ := ⟨fun h => ⟨h,trivial⟩,And.left⟩

/-- Precomposition with get can turn even ownership into a predicate
that fails the growth condition required by Assertion. -/
theorem noProjection :
    ¬ ∃ Q : Assertion (Bool ⊗ᵍ Bool), ∀ a : Good (Bool ⊗ᵍ Bool),
      Q.holds a ↔ (Assertion.own true).holds ⟨forgetful.get a.val,
        forgetful.get_valid _ a.property⟩ := by
  rintro ⟨Q,hQ⟩
  let a : Good (Bool ⊗ᵍ Bool) := ⟨⟨true,false⟩,trivial,trivial⟩
  let b : Good (Bool ⊗ᵍ Bool) := ⟨⟨true,true⟩,trivial,trivial⟩
  have ha := (hQ a).mpr (extends_refl true)
  have ab : Extends a.val b.val := ⟨⟨false,true⟩,rfl⟩
  obtain ⟨f,hf⟩ := (hQ b).mp (Q.grow ab ha)
  change (true || f) = false at hf
  cases f <;> contradiction

end Resources

section Stages
open Uniformity Cell Vault
/-- The forward rule for completed WPs cannot be used in the argument
of a wand. Such a rule would export an unchecked recursive assumption. -/
theorem noNegative :
    letI := (store Memory).updates
    let w := model emptyCode
    ¬ (∀ (σ : Stage w) (R : PropM),
      (wp w ⊤ (.ret 0) absurdPost -∗ₙ R) ⊢ₙ σ.run ⊤ (.ret 0) absurdPost -∗ₙ R) := by
  letI := (store Memory).updates
  intro w h
  apply noExport
  intro σ
  exact Complete.trans BI.emp_sep.mpr
    (BI.wand_elim (Complete.trans (BI.wand_intro BI.emp_sep.mp) (h σ _)))

end Stages
end Noel.Tests.LibraryFiber
