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

section
variable [LogicFor w]

/--
info:
□Hf : { P } e @ E { P }
∗HP : P
⊢ WP e @ E { P }
-/
#guard_msgs in
theorem applyCallback (e : L.Expr) (P : A) (E : CoPset) :
    (□ { P } e @ E { P }) ∗ P ⊢ WP e @ E { P } := by
  iintro ⟨#Hf, HP⟩
  show_library_goal
  wp_apply Hf using [HP] as v HP
  iexact HP

/--
info: Noel.Tests.Uniformity.applyCallback {L : Language} {A : Type} [BI A] [Persistence A] [MaskedUpdate A] (w : World L A)
  [LogicFor w] (e : L.Expr) (P : A) (E : CoPset) : □ { P } e @ E { P } ∗ P ⊢ WP e @ E { P }
-/
#guard_msgs in
#check applyCallback

abbrev callback (e : L.Expr) (P : A) : A := □ { P } e { P }

/-- There is no WP or triple to discover in this statement. -/
theorem hidden (e : L.Expr) (P : A) : callback w e P ⊢ callback w e P := by
  iintro H
  iexact H

/-- A premise before the colon uses the same environment as the conclusion. -/
theorem consume (e : L.Expr) (P : A) (k : P ⊢ WP e { P }) : P ⊢ WP e { P } := k

example {P : A} (e : L.Expr) (h : P ⊢ WP e { P }) : P ⊢ WP e { P } :=
  consume w e P h

abbrev Law : Prop := ∀ (e : L.Expr) (P : A), callback w e P ∗ P ⊢ WP e { P }

theorem provider : Law w := fun e P => applyCallback w e P ⊤

end

/- Transparent predicate definitions can use the same proof introduction
as laws. Proof mode must still recognize the box under the abbreviation. -/
abbrev fixedCallback : closed w => L.Expr → A → A := by
  wp_closed
  exact fun e P => □ { P } e { P }

example (e : L.Expr) (P : A) :
    closed w => fixedCallback w e P ∗ P ⊢ WP e { P } := by
  wp_closed
  iintro ⟨#H, HP⟩
  wp_apply H using [HP] as v HP
  iexact HP

theorem fixed (e : L.Expr) (P : A) :
    closed w => callback w e P ∗ P ⊢ WP e { P } := by
  wp_closed
  exact provider w e P

theorem reuse [LogicFor w] (e : L.Expr) (P : A) :
    callback w e P ∗ P ⊢ WP e { P } := by
  fail_if_success exact fixed w e P
  have same : callback w e P ⊢ □ { P } e { P } := hidden w e P
  have call : (□ { P } e { P }) ∗ P ⊢ WP e { P } := provider w e P
  exact Complete.trans (Noel.BI.sep_left same) call

/-- Generic and indexed libraries can call each other. -/
example [c : Local.Logic] (e : Local.Expr) (P : Local.Assertion) (E : CoPset) :
    (□ { P } e @ E { P }) ∗ P ⊢ WP e @ E { P } :=
  applyCallback c.world e P E

example (σ : Hypotheses w) (e : L.Expr) (P : A) :
    letI : LogicFor w := ⟨σ⟩
    (□ { P } e { P }) ∗ P ⊢ WP e { P } := by
  letI : LogicFor w := ⟨σ⟩
  exact reuse w e P

/- A pending proof and a completed premise may use different worlds. -/
example [Noel.Affine A] [LogicFor w] (u : World L A) (e : L.Expr) (P : A) (Q : L.Val → A) :
    (closed u => { P } e { y => Q y }) ∗
      ({ P } e { y => Q y }) ∗ P ⊢ WP e { y => Q y } := by
  iintro ⟨Hforeign,Hcurrent,HP⟩
  fail_if_success wp_apply Hforeign using [HP] as v H
  wp_apply Hcurrent using [HP] as v H
  iexact H

/- A provider passed as a field must work for every future caller. -/
class CallbackLaw (w : World L A) : Prop where
  run [LogicFor w] (e : L.Expr) (P : A) : callback w e P ∗ P ⊢ WP e { P }

abbrev FixedLaw (e : L.Expr) (P : A) : Prop :=
  closed w => callback w e P ∗ P ⊢ WP e { P }

section
local instance : CallbackLaw w where
  run e P := provider w e P

theorem throughField [LogicFor w] (e : L.Expr) (P : A) :
    callback w e P ∗ P ⊢ WP e { P } :=
  CallbackLaw.run (w := w) e P

theorem viaFixed (e : L.Expr) (P : A) : FixedLaw w e P := by
  wp_closed
  exact CallbackLaw.run (w := w) e P
end

example (outer : Hypotheses w) [LogicFor w] (e : L.Expr) (P : A) :
    callback w e P ∗ P ⊢ WP e { P } := by
  have other := (letI : LogicFor w := ⟨outer⟩; throughField w e P)
  fail_if_success exact other
  fail_if_success have _ := (inferInstance : CallbackLaw w)
  fail_if_success exact viaFixed w e P
  exact throughField w e P

/- Even when two worlds have the same carrier, a requested world must match. -/
example (u : World L A) [a : LogicFor w] [_b : LogicFor u] :
    (inferInstance : LogicFor w) = a := rfl

abbrev named [c : Local.Logic] (e : Local.Expr) (P : Local.Assertion) : Local.Assertion :=
  □ { P } e { P }

section
variable [c : Local.Logic] [h : LogicFor c.world] (e : c.lang.Expr) (P : c.carrier)
/-- error: Ambiguous program environment. Keep one [LogicFor w] or [c : Logic] in scope, or select completed WP with `closed w => …`. -/
#guard_msgs (error, drop info) in
#check WP e { emp }
/-- error: Ambiguous program environment. Keep one [LogicFor w] or [c : Logic] in scope, or select completed WP with `closed w => …`. -/
#guard_msgs (error, drop info) in
#check named e P

example : named (c := c) e P = @named c e P := rfl
end

section
variable (u : World L A) (e : L.Expr) (P : A)
section
variable [LogicFor w] [LogicFor u]
/-- error: Ambiguous program environment. Keep one [LogicFor w] or [c : Logic] in scope, or select completed WP with `closed w => …`. -/
#guard_msgs (error, drop info) in
#check WP e { P }
/-- error: Ambiguous program environment. Keep one [LogicFor w] or [c : Logic] in scope, or select completed WP with `closed w => …`. -/
#guard_msgs (error, drop info) in
#check TOTAL { P } e { P }
/-- error: Ambiguous program environment. Keep one [LogicFor w] or [c : Logic] in scope, or select completed WP with `closed w => …`. -/
#guard_msgs (error, drop info) in
#check named e P

/-- error: Ambiguous program environment. Keep one [LogicFor w] or [c : Logic] in scope, or select completed WP with `closed w => …`. -/
#guard_msgs in
theorem cannotChooseByOrder : named e P = callback u e P := rfl

example : (closed w => named e P) = (@callback _ _ _ _ _ w .closed e P) := rfl
example : callback w e P ⊢ callback w e P := hidden w e P

-- An explicit boundary still picks the requested interpretation.
example : (closed w => callback w e P) = (@callback _ _ _ _ _ w .closed e P) := rfl
end
section
variable [LogicFor u] [LogicFor w]
/-- error: Ambiguous program environment. Keep one [LogicFor w] or [c : Logic] in scope, or select completed WP with `closed w => …`. -/
#guard_msgs (error, drop info) in
#check TWP e { P }
/-- error: Ambiguous program environment. Keep one [LogicFor w] or [c : Logic] in scope, or select completed WP with `closed w => …`. -/
#guard_msgs (error, drop info) in
#check { P } e { P }
/-- error: Ambiguous program environment. Keep one [LogicFor w] or [c : Logic] in scope, or select completed WP with `closed w => …`. -/
#guard_msgs (error, drop info) in
#check named e P
end

section
variable [a : LogicFor w] [b : LogicFor w]
/-- error: Ambiguous program environment. Keep one [LogicFor w] or [c : Logic] in scope, or select completed WP with `closed w => …`. -/
#guard_msgs (error, drop info) in
#check callback w e P

example : (closed w => callback w e P) = (@callback _ _ _ _ _ w .closed e P) := rfl
end
section
variable (σ : Hypotheses w)
/-- error: No program environment. Supply [LogicFor w] or [c : Logic], or use `closed w => …` for completed WP. -/
#guard_msgs (error, drop info) in
#check WP e { P }

example [h : LogicFor u] (_other : Hypotheses w) :
    (WP e { P } : A) = h.hypotheses.judges ⊤ e (fun _ => P) := rfl
end
end

/- A closed proof in an open context uses the requested interpretation
even if its first ordinary argument is another family of assumptions. -/
example [outer : LogicFor w] (u : World L A) (e : L.Expr) (P : A) :
    closed w => ∀ (_other : Hypotheses u), callback w e P ∗ P ⊢ WP e { P } := by
  wp_closed
  intro _
  have other := (letI := outer; provider w e P)
  fail_if_success exact other
  exact provider w e P

/-- info: (closed u => WP e { P }) ⊢ closed u => WP e { P } -/
#guard_msgs in
example (u : World L A) (e : L.Expr) (P : A) :
    closed w => (closed u => WP e { P }) ⊢ (closed u => WP e { P }) := by
  wp_closed
  show_library_goal
  iintro H
  iexact H

/--
info:
∗H : WP e { P }
⊢ WP e { P }
-/
#guard_msgs in
example (e : L.Expr) (P : A) : closed w => WP e { P } ⊢ WP e { P } := by
  wp_closed
  iintro H
  show_library_goal
  iexact H

example : ∀ (_h : Hypotheses w), True := by
  fail_if_success wp_closed
  intro _
  trivial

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
