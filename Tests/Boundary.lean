import Lean.Util.CollectAxioms
import Noel.Program.Adequacy
import Noel.Program.Progress
import Noel.Program.Rules
import Noel.Canon.Soundness

/-! Regression test for semantic dependencies. This file deliberately imports
the full semantic stack without opening Carol. Check the transitive imports. -/
open Lean in
run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames do
    if (`Iris).isPrefixOf n &&
        !((`Iris.Std).isPrefixOf n || (`Iris.Init).isPrefixOf n) then
      throwError "The semantic stack acquired a dependency on {n}"
  for n in #[``Noel.Frame.universal, ``Noel.Fiber.bi, ``Noel.Fiber.equal_adj,
      ``Noel.wp_frame_core, ``Noel.twp_frame_core, ``Noel.Assertion.bi, ``Noel.Assertion.basic, ``Noel.wp_unfold, ``Noel.twp_unfold] do
    if (← collectAxioms n).contains `sorryAx then
      throwError "{n} depends on a placeholder"
