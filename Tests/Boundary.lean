import Lean.Util.CollectAxioms
import Noel.Program.Adequacy
import Noel.Program.Progress
import Noel.Program.Invariant
import Noel.Canon.Stage
import Noel.Ghost.Agreement
import Noel.Vault.Signature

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

  -- Check the declaration bodies as well as imports. An unused Fiber import
  -- or a family appearing only in a type cannot satisfy this test.
  for (root, required) in #[
      (``Noel.Vault.Store.shift, #[``Noel.Fiber.Update.eval, ``Noel.Fiber.Update.world]),
      (``Noel.FP.least, #[``Noel.Fiber.order]),
      (``Noel.FP.greatest, #[``Noel.Fiber.order]),
      (``Noel.FP.least_pull, #[``Noel.Fiber.forallAlong_adj]),
      (``Noel.FP.greatest_pull, #[``Noel.Fiber.existsAlong_adj]),
      (``Noel.stepWP, #[``Noel.Fiber.forallF, ``Noel.Fiber.masked, ``Noel.Fiber.Update.run]),
      (``Noel.Canon.seed, #[``Noel.Fiber.existsAlong]),
      (``Noel.Canon.bindLayer, #[``Noel.Fiber.existsF]),
      (``Noel.wp, #[``Noel.Fiber.Lifting.eval, ``Noel.Fiber.Equation.interpret, ``Noel.FP.over]),
      (``Noel.twp, #[``Noel.Fiber.Lifting.eval, ``Noel.Fiber.Equation.interpret, ``Noel.FP.over]),
      (``Noel.wp_eq, #[``Noel.FP.over_at]),
      (``Noel.wp_subst, #[``Noel.Fiber.Lifting.subst, ``Noel.FP.over_subst]),
      (``Noel.wp_post_frame, #[``Noel.Fiber.Lifting.eval_transport])] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    repeat
      let name :: rest := todo | break
      todo := rest
      if seen.contains name then continue
      seen := seen.insert name
      let some decl := env.find? name | continue
      let some body := decl.value? (allowOpaque := true) | continue
      for dep in body.getUsedConstants do
        if (`Noel).isPrefixOf dep then todo := dep :: todo
    for dep in required do
      unless seen.contains dep do
        throwError "{root} no longer uses {dep}"
