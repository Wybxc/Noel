import Studies.Modularity.Ambient
import Examples.Closed

/-! Which uses of an ambient WP would be unsound? -/
namespace Noel.Study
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
example {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
    (w : World L A) (e : L.Expr) (P : A) (E : CoPset) :
    uniform w => (□ { P } e @ E { P }) ∗ P ⊢ WP e @ E { P } := by
  wp_library
  iintro ⟨#Hf, HP⟩
  show_library_goal
  wp_apply Hf using [HP] as v HP
  iexact HP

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
    letI := (store Memory).updates
    let w := model emptyCode
    ¬ (∀ σ : Stage w, σ.run ⊤ (.ret 0) absurdPost ⊢ₙ wp w ⊤ (.ret 0) absurdPost) := by
  letI := (store Memory).updates
  intro w exportAll
  have invalid : Connectives.emp ⊢ₙ wp w ⊤ (.ret 0) absurdPost :=
    Complete.trans (assumeEntry w badEntries ()) (exportAll (localStage w badEntries))
  have safe : (lang emptyCode).Safe (.ret 0) 0 (fun _ => False) := by
    apply adequacy (store Memory) w
    let u : Memory := ⟨.one 0, .unit⟩
    have hu : RA.valid u := ⟨0, Or.inr rfl, Or.inl rfl⟩
    refine ⟨⟨start u, start_valid hu⟩, ?_⟩
    exact BI.sep_right (Complete.trans BI.sep_emp.mpr (BI.sep_right invalid))
      _ (start_pool hu)
  exact safe.result .refl (v := 0) rfl

theorem noUnfold :
    letI := (store Memory).updates
    let w := model emptyCode
    ¬ (∀ σ : Stage w, FP.Below (interpretation σ) (stepWP w (interpretation σ))) := by
  letI := (store Memory).updates
  intro w unfoldAll
  apply noExport
  intro σ
  rw [wp_eq]
  exact FP.coinduct (unfoldAll σ) ⟨⊤,.ret 0,absurdPost⟩

end Counterexample
end Noel.Study
