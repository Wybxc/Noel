import Tests.Modularity.Uniform

/-! Implicit choices are checked where a term is elaborated. -/
namespace Noel.Tests.Environment
open Noel.Carol Noel.Tests.Uniformity Jingle.BI
variable {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w u : World L A) (e : L.Expr) (P : A)

-- Ordinary Lean instance search is unchanged outside Carol's local scope.
example [_a : LogicFor w] [b : LogicFor w] :
    callback w e P = @callback _ _ _ _ _ w b e P := rfl

-- The guard composes with independent term elaborators in both scope orders.
namespace Client
open Lean Elab Term
@[scoped term_elab Lean.Parser.Term.app]
meta def application : TermElab := fun stx _ => do
  if stx[0].isIdent && stx[0].getId == `envTestCall then
    return mkNatLit 17
  throwUnsupportedSyntax
@[scoped term_elab ident]
meta def symbol : TermElab := fun stx _ => do
  if stx.getId == `envTestConst then return mkNatLit 23
  throwUnsupportedSyntax
end Client
section
open scoped Client Noel.Carol.Local
example [_a : LogicFor w] [_b : LogicFor u] : envTestCall 0 + envTestConst = 40 := rfl
example [_a : LogicFor w] [_b : LogicFor u] : True := by
  fail_if_success have _ : A := named e P
  trivial
end
section
open scoped Noel.Carol.Local Client
example [_a : LogicFor w] [_b : LogicFor u] : envTestCall 0 + envTestConst = 40 := rfl
example [_a : LogicFor w] [_b : LogicFor u] : True := by
  fail_if_success have _ : A := named e P
  trivial
end

open scoped Noel.Carol.Local

-- This term elaborates without the editor's information tree.
open Lean Elab Term in
local elab "unrecorded% " t:term : term <= expected =>
  withEnableInfoTree false <| elabTerm t expected

/-- error: Ambiguous program environment. Specify the world or instance, select one with `letI`, or use `closed w => …` for completed WP. -/
#guard_msgs (error, drop info) in
#check fun [LogicFor w] [LogicFor w] => unrecorded% @callback _ _ _ _ _ w _ e P

example [a : LogicFor w] [_b : LogicFor u] :
    (unrecorded% callback w e P) = @callback _ _ _ _ _ w a e P := rfl

abbrev Env := LogicFor w
abbrev takes [env : Env w] : A := callback w e P
abbrev Laws := ∀ [LogicFor w], Law w

-- The expected type determines the environment of the entire provider.
example [_a : LogicFor w] : Laws w := provider w
example [_a : LogicFor w] (f : Laws w) : Laws w := f

-- A failed elaboration can be caught inside a tactic. An underscore in an
-- instance argument still requests synthesis, even under @.
example [a : LogicFor w] [b : LogicFor w] :
    (letI := a; callback w e P) = @callback _ _ _ _ _ w a e P ∧
    takes w e P (env := b) = @callback _ _ _ _ _ w b e P := by
  fail_if_success have _ : A := callback w e P
  fail_if_success have _ : A := @callback _ _ _ _ _ w _ e P
  fail_if_success have _ : A := takes w e P
  fail_if_success have _ : LogicFor w := inferInstance
  fail_if_success have _ : A := named e P
  exact ⟨rfl, rfl⟩

-- A fixed index can come from a packed environment, even with two in scope.
example [c : Local.Logic] [d : Local.Logic] :
    (inferInstance : LogicFor c.world).hypotheses = c.hypotheses ∧
    (inferInstance : LogicFor d.world).hypotheses = d.hypotheses := ⟨rfl, rfl⟩

-- A direct packed instance has priority over an indirect one in Lean.
-- A nested selection must never silently use an older interpretation.
example [a : LogicFor w] [b : LogicFor u] :
    (closed u => callback w e P) = @callback _ _ _ _ _ w a e P ∧
    (letI := b; named e P) = callback u e P := by
  fail_if_success have _ : A := (closed u => letI := a; named e P)
  fail_if_success have _ : A := (closed u => letI := a; WP e { P })
  exact ⟨rfl, rfl⟩

-- Parse the rendered goal as text, without the original syntax tree or
-- editor annotations. Comparing expressions catches a change of assumptions.
open Lean Elab Tactic Meta in
local elab "check_readback" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let text := (← ppExpr target).pretty
  let .ok stx := Parser.runParserCategory (← getEnv) `term text
    | throwError "Could not parse the printed goal: {text}"
  let back ← elabTermEnsuringType stx (some (mkSort .zero))
  if back.hasExprMVar then throwError "The printed goal left unsolved arguments: {text}"
  unless ← withNewMCtxDepth (isDefEq target back) do
    throwError "The printed goal changed meaning: {text}"

open Lean Elab Tactic in
local elab "show_env_goal" : tactic => withMainContext do
  logInfo (← getMainTarget)

/- A hidden callback with the wrong assumptions cannot discharge the
goal. Its displayed hypothesis must also be visibly different. -/
/--
info:
∗Ha :
letI := a;
callback w e P
∗Hb :
letI := b;
callback w e P
⊢
letI := b;
callback w e P
-/
#guard_msgs in
example [Noel.BIAffine A] [a : LogicFor w] [b : LogicFor w] :
    @callback _ _ _ _ _ w a e P ∗ @callback _ _ _ _ _ w b e P ⊢
      (letI := b; callback w e P) := by
  iintro ⟨Ha,Hb⟩
  show_env_goal
  fail_if_success iexact Ha
  iexact Hb

/--
info:
((letI := Local.ofWorld w a.hypotheses;
    named e P) =
    letI := Local.ofWorld u b.hypotheses;
    named e P) →
  True
-/
#guard_msgs in
example [a : LogicFor w] [b : LogicFor u] :
    @named (Local.ofWorld w a.hypotheses) e P = @named (Local.ofWorld u b.hypotheses) e P → True := by
  show_env_goal
  check_readback
  exact fun _ => trivial

-- A pre-existing packed instance can block the short binding. The explicit
-- view printed in that case can be pasted back without choosing the wrong WP.
/--
info: (letI := Local.ambient (h := a);
  WP e { P }) =
  a.hypotheses.judges ⊤ e fun x => P
-/
#guard_msgs in
example [a : LogicFor w] [_c : Local.Logic] :
    (letI := Local.ambient (h := a); WP e { P }) =
      a.hypotheses.judges ⊤ e (fun _ => P) := by
  fail_if_success have _ : A := (letI := a; WP e { P })
  show_env_goal
  check_readback
  rfl

/--
info: ((letI := a;
    WP e { callback w e P }) =
    letI := b;
    WP e { callback w e P }) →
  True
-/
#guard_msgs in
example [a : LogicFor w] (b : Env w) :
    (letI := a; WP e { callback w e P }) =
      (letI := b; WP e { callback w e P }) → True := by
  show_env_goal
  check_readback
  exact fun _ => trivial

example [a : LogicFor w] [b : LogicFor w] (other : Canon.Hypotheses w) :
    (@callback _ _ _ _ _ w a e P, @callback _ _ _ _ _ w b e P) =
      (@callback _ _ _ _ _ w .closed e P, @callback _ _ _ _ _ w ⟨other⟩ e P) → True := by
  check_readback
  exact fun _ => trivial

end Noel.Tests.Environment
