import Noel.Carol.Recursion
import Examples.Closed

/-! Which uses of an ambient WP would be unsound? -/
namespace Noel.Tests.Uniformity
open Canon Carol Iris.Std
open scoped Carol.Local

section Display
open Iris.BI

open Lean Elab Tactic in
local elab "show_library_goal" : tactic => withMainContext do
  logInfo (← getMainTarget)

/--
info:
□Hf : { P } e @ E { P }
∗HP : P
⊢ WP e @ E { P }
-/
#guard_msgs in
theorem applyCallback {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
    (w : World L A) : uniform w => ∀ (e : L.Expr) (P : A) (E : CoPset),
      (□ { P } e @ E { P }) ∗ P ⊢ WP e @ E { P } := by
  wp_library
  intro e P E
  iintro ⟨#Hf, HP⟩
  show_library_goal
  wp_apply Hf using [HP] as v HP
  iexact HP

/--
info: Noel.Tests.Uniformity.applyCallback {L : Language} {A : Type} [BI A] [Persistence A] [MaskedUpdate A] (w : World L A) :
  uniform w => ∀ (e : L.Expr) (P : A) (E : CoPset), □ { P } e @ E { P } ∗ P ⊢ WP e @ E { P }
-/
#guard_msgs in
#check applyCallback

section
open Carol.Local
variable [c : Logic] (P : Local.Assertion) (e : Expr) (E : CoPset)
/-- info: uniform => { P } e @ E { P } ∗ P ⊢ WP e @ E { P } : Prop -/
#guard_msgs in
#check (uniform => ({ P } e @ E { P }) ∗ P ⊢ WP e @ E { P })
end

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]

/- A local Logic already in scope must not capture either the callback
or the goal under the new binder. Both worlds have identical carriers. -/
example {L : Language} [Noel.Affine A] (w u : World L A) (e : L.Expr) (P : A) (Q : L.Val → A) :
    letI := Local.ofWorld u
    uniform w => (letI := Local.ofWorld u; { P } e { y => Q y }) ∗
      ({ P } e { y => Q y }) ∗ P ⊢ WP e { y => Q y } := by
  letI := Local.ofWorld u
  wp_library
  iintro ⟨Hforeign,Hcurrent,HP⟩
  fail_if_success wp_apply Hforeign using [HP] as v H
  wp_apply Hcurrent using [HP] as v H
  iexact H

end Display

section Counterexample
open Cell Vault
open scoped Noel.Logic

/- A local seed can claim a false post even on a value. The physical
safety theorem at the empty execution refutes an unrestricted export.
Unlike a failed proof search, this proves impossibility in the model. -/
abbrev emptyCode : Code := fun _ _ => none
abbrev absurdPost (_ : Nat) : PropM := Connectives.pure False
abbrev badEntries : Unit → Entry (lang emptyCode) PropM :=
  fun _ => ⟨⟨⊤, .ret 0, absurdPost⟩, Connectives.emp⟩

theorem noExport :
    letI := (Vault.model Memory).updates
    let w := Cell.model emptyCode
    ¬ (∀ σ : Hypotheses w, σ.judges ⊤ (.ret 0) absurdPost ⊢ₙ wp w ⊤ (.ret 0) absurdPost) := by
  letI := (Vault.model Memory).updates
  intro w exportAll
  have invalid : Connectives.emp ⊢ₙ wp w ⊤ (.ret 0) absurdPost :=
    Complete.trans (assumeEntry w badEntries ()) (exportAll (withEntries w badEntries))
  have safe : (lang emptyCode).Safe (.ret 0) 0 (fun _ => False) := by
    apply adequacy (Vault.model Memory) w
    let u : Memory := ⟨.one 0, .unit⟩
    have hu : RA.valid u := ⟨0, Or.inr rfl, Or.inl rfl⟩
    refine ⟨⟨start u, start_valid hu⟩, ?_⟩
    exact BI.sep_right (Complete.trans BI.sep_emp.mpr (BI.sep_right invalid))
      _ (start_pool (denote (s := Memory)) hu)
  exact safe.result .refl (v := 0) rfl

theorem noUnfold :
    letI := (Vault.model Memory).updates
    let w := Cell.model emptyCode
    ¬ (∀ σ : Hypotheses w, FP.Below (Canon.Hypotheses.family σ) (stepWP w (Canon.Hypotheses.family σ))) := by
  letI := (Vault.model Memory).updates
  intro w unfoldAll
  apply noExport
  intro σ
  exact FP.coinduct (unfoldAll σ) ⟨⊤,.ret 0,absurdPost⟩

end Counterexample
end Noel.Tests.Uniformity
