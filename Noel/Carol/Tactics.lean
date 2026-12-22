import Noel.Carol.Focus
import Noel.Program.Rules

namespace Noel.Carol
open Iris Iris.BI
open Lean

section
open Elab Tactic

/-- Direct framing has priority. A case split in a reducible predicate can
expose another named bundle. Never unfold a regular definition or reopen a
head already tried on this branch. -/
private partial def frameInputs (seen : NameSet) : TacticM Unit := withMainContext do
  evalTactic (← `(tactic| first | iempintro | (iframe ∗ # <;> try iempintro) | skip))
  if (← getUnsolvedGoals).isEmpty then return
  let some goal := Iris.ProofMode.parseIrisGoal? (← getMainTarget)
    | throwError "expected a proof-mode goal"
  let t := (← instantiateMVars goal.goal).consumeMData.headBeta
  let some name := t.getAppFn.constName? | throwError "expected a named precondition"
  unless !seen.contains name && (← isReducible name) do
    throwError "cannot match the selected inputs to {goal.goal}"
  let n := mkIdent name
  evalTactic (← `(tactic| isimp only [$n:ident]))
  withIncRecDepth <| frameInputs (seen.insert name)

elab "carol_inputs" : tactic => focus (frameInputs {})
end

open Elab Tactic in
elab "carol_mismatch " spec:pmTerm " using " "[" inputs:ident* "]" : tactic =>
    withMainContext do
  let some goal := Iris.ProofMode.parseIrisGoal? (← getMainTarget)
    | throwError "wp_apply expects a proof-mode goal"
  let selected := String.intercalate " " (inputs.toList.map (·.getId.toString))
  throwErrorAt spec "wp_apply could not use {spec} with [{selected}] in{indentExpr goal.goal}\nCheck the evaluation position, mask, mode and selected resources."

/-- Apply a contract at a certified evaluation position or the whole goal. Materialize
the selected proof-mode term once. This also consumes a linear specification.
Only the listed inputs and the specification enter the left premise.
Under local hypotheses a completed specification can enter through Hypotheses.known.
The TWP alternatives preserve the total continuation and mask. -/
macro "wp_apply " h:pmTerm " using " "[" rs:ident* "]" " as " v:ident hv:icasesPat : tactic => do
  let names := rs.toList.map (·.getId)
  unless names.eraseDups.length == names.length do
    Macro.throwError "wp_apply: each input can be selected only once"
  -- Commit to a cut only after its whole left premise has been discharged.
  -- A contract may describe the entire sequence, including its continuation.
  let useSpec ← `(tactic| (
    isplitl [Hspec $rs*]
    · first | iapply Hspec | (iapply Canon.Hypotheses.known; iapply Hspec)
      all_goals carol_inputs))
  `(tactic| (
    ihave Hspec := $h:pmTerm
    first | carol_focus $useSpec
          | (iapply wp_wand; $useSpec)
          | (iapply Canon.Hypotheses.wand; $useSpec)
          | (iapply twp_wand; $useSpec)
          | carol_mismatch $h:pmTerm using [$rs*]
    try iclear Hspec
    iintro %$v Hpost
    icases Hpost with $hv:icasesPat))

/-- A recursive postcondition can reduce to a lambda after a case split.
Expose its result to the next proof-mode command without running simp rules. -/
macro "wp_ret" : tactic =>
  `(tactic| (first | iapply wp_return | iapply Canon.Hypotheses.ret | iapply twp_return) <;>
    try ieval (dsimp only))

section
open Iris.Std
open scoped Local

scoped macro "wp_library" : tactic =>
  `(tactic| (intro h; letI := Local.ofWorld _ h))

/-- Expose same-mask updates using `iapply wp_update` after introducing resources. -/
theorem wp_update [c : Local.Logic] {a : Local.Expr} {P : Local.Val → Local.Assertion}
    {F : CoPset} :
    (|={F}=> WP a @ F { v => P v }) ⊢ WP a @ F { v => P v } :=
  c.hypotheses.absorb

end
end Noel.Carol
