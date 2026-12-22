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

variable {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World L A)

section
variable (e : L.Expr) (P : A)
/-- info: closed w => WP e { P } ∗ P : A -/
#guard_msgs in
#check closed w => WP e { P } ∗ P
end

/--
info:
□Hf : { P } e @ E { P }
∗HP : P
⊢ WP e @ E { P }
-/
#guard_msgs in
library w where
  theorem applyCallback (e : L.Expr) (P : A) (E : CoPset) :
      (□ { P } e @ E { P }) ∗ P ⊢ WP e @ E { P } := by
    iintro ⟨#Hf, HP⟩
    show_library_goal
    wp_apply Hf using [HP] as v HP
    iexact HP

/--
info: Noel.Tests.Uniformity.applyCallback {L : Language} {A : Type} [BI A] [Persistence A] [MaskedUpdate A] (w : World L A) :
  library w => ∀ (e : L.Expr) (P : A) (E : CoPset), □ { P } e @ E { P } ∗ P ⊢ WP e @ E { P }
-/
#guard_msgs in
#check applyCallback

library w where
  abbrev callback (e : L.Expr) (P : A) : A := □ { P } e { P }

  abbrev Law : Prop :=
    ∀ (e : L.Expr) (P : A), callback w e P ∗ P ⊢ WP e { P }

  /-- The statement contains no explicit WP or triple. -/
  theorem hidden (e : L.Expr) (P : A) : callback w e P ⊢ callback w e P := by
    iintro H
    iexact H

  /-- A callback in a binder gets the very same hypotheses as the conclusion. -/
  theorem consume (e : L.Expr) (P : A) (k : P ⊢ WP e { P }) : P ⊢ WP e { P } :=
    k

theorem provider : Law w := by
  wp_library
  intro e P
  exact applyCallback w e P ⊤

closed w where
  theorem fixed (e : L.Expr) (P : A) : callback w e P ∗ P ⊢ WP e { P } :=
    provider w e P

library w where
  theorem reuse (e : L.Expr) (P : A) : callback w e P ∗ P ⊢ WP e { P } := by
    fail_if_success exact fixed w e P
    have same : callback w e P ⊢ □ { P } e { P } := hidden w e P
    have call : (□ { P } e { P }) ∗ P ⊢ WP e { P } := provider w e P
    exact Complete.trans (Noel.BI.sep_left same) call

  example {P : A} (e : L.Expr) (h : P ⊢ WP e { P }) : P ⊢ WP e { P } :=
    consume w e P h

/-- A plain logic parameter is already polymorphic. -/
example [c : Local.Logic] (e : Local.Expr) (P : Local.Assertion) (E : CoPset) :
    (□ { P } e @ E { P }) ∗ P ⊢ WP e @ E { P } :=
  applyCallback c.world e P E

/- A proof can select any pending assumptions. Application needs no manual
selection, even when the environment is introduced by an ordinary letI. -/
example (σ : Hypotheses w) (e : L.Expr) (P : A) :
    letI := Local.ofWorld w σ
    (□ { P } e { P }) ∗ P ⊢ WP e { P } := by
  letI := Local.ofWorld w σ
  exact reuse w e P

/- An environment outside the binder must not capture either end of a call. -/
example [Noel.Affine A] (u : World L A) (e : L.Expr) (P : A) (Q : L.Val → A) :
    letI := Local.ofWorld u .closed
    library w => (closed u => { P } e { y => Q y }) ∗
      ({ P } e { y => Q y }) ∗ P ⊢ WP e { y => Q y } := by
  letI := Local.ofWorld u .closed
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
