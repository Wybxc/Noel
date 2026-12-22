import Noel.Carol.Focus
import Noel.Program.Rules

namespace Noel.Carol
open Iris Iris.BI
open Lean

/-- Apply a contract at a certified evaluation position or the whole goal. Materialize
the selected proof-mode term once. This also consumes a linear specification.
Only the listed inputs and the specification enter the left premise.
In a staged goal a completed specification can enter through Stage.known.
The TWP alternatives preserve the total continuation and mask. -/
macro "wp_apply " h:pmTerm " using " "[" rs:ident* "]" " as " v:ident hv:icasesPat : tactic => do
  let names := rs.toList.map (·.getId)
  unless names.eraseDups.length == names.length do
    Macro.throwError "wp_apply: each input can be selected only once"
  -- Commit to a cut only after its whole left premise has been discharged.
  -- A contract may describe the entire sequence, including its continuation.
  let useSpec ← `(tactic| (
    isplitl [Hspec $rs*]
    · first | iapply Hspec | (iapply Canon.Stage.known; iapply Hspec)
      all_goals first | iempintro | (iframe ∗ # <;> iempintro)))
  `(tactic| (
    ihave Hspec := $h:pmTerm
    first | carol_focus $useSpec
          | (iapply wp_wand; $useSpec)
          | (iapply Canon.Stage.wand; $useSpec)
          | (iapply twp_wand; $useSpec)
    try iclear Hspec
    iintro %$v Hpost
    icases Hpost with $hv:icasesPat))

macro "wp_ret" : tactic =>
  `(tactic| first | iapply wp_return | iapply Canon.Stage.ret | iapply twp_return)

section
open Iris.Std
open scoped Local

scoped macro "wp_library" : tactic =>
  `(tactic| (intro c; letI := Ambient.context c))

/-- Expose same-mask updates using `iapply wp_update` after introducing resources. -/
theorem wp_update [c : Local.Logic] {a : Local.Expr} {P : Local.Val → Local.Assertion}
    {F : CoPset} :
    (|={F}=> WP a @ F { v => P v }) ⊢ WP a @ F { v => P v } :=
  c.stage.absorb

end
end Noel.Carol
