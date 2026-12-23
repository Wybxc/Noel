import Lean.Util.CollectAxioms
import Noel.Program.Adequacy
import Noel.Program.Progress
import Noel.Program.Invariant
import Noel.Program.Lifting
import Noel.Canon.Hypotheses
import Noel.Ghost.Agreement

/-! Regression test for semantic dependencies. This file deliberately imports
the full semantic stack without opening Carol. Check the transitive imports. -/
open Lean in
run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames do
    if (`Jingle).isPrefixOf n &&
        !((`Jingle.Std).isPrefixOf n || n == `Jingle.BI.Base || n == `Jingle.BI.Mask) then
      throwError "The semantic stack acquired a dependency on {n}"
  for n in #[``Noel.Frame.universal, ``Noel.Fiber.bi, ``Noel.Fiber.equal_adj,
      ``Noel.wp_frame_core, ``Noel.twp_frame_core, ``Noel.Assertion.bi, ``Noel.Assertion.basic, ``Noel.wp_unfold, ``Noel.twp_unfold] do
    if (← collectAxioms n).contains `sorryAx then
      throwError "{n} depends on a placeholder"

  -- Look through proof bodies. A parameterized rule has to reuse its scalar
  -- rule. The scalar rule must work without constructing a family over contexts.
  for (root, required, forbidden) in #[
      (``Noel.Vault.Store.shift, #[``Noel.worldShift], #[``Noel.Fiber.masked]),
      (``Noel.FP.least, #[``Noel.Fiber.order], #[]),
      (``Noel.FP.greatest, #[``Noel.Fiber.order], #[]),
      (``Noel.FP.least_pull, #[``Noel.Fiber.forallAlong_adj], #[]),
      (``Noel.FP.greatest_pull, #[``Noel.Fiber.existsAlong_adj], #[]),
      (``Noel.stepWP, #[``Noel.children, ``Noel.MaskedUpdate.shift], #[``Noel.Fiber.masked]),
      (``Noel.Canon.seed, #[``Noel.Fiber.existsAlong], #[]),
      (``Noel.Canon.bindLayer, #[``Noel.someOf], #[``Noel.Fiber.existsF]),
      (``Noel.wp, #[``Noel.FP.greatest, ``Noel.stepWP], #[``Noel.Frame.inContext, ``Noel.FP.over]),
      (``Noel.twp, #[``Noel.FP.least, ``Noel.stepWP], #[``Noel.Frame.inContext, ``Noel.FP.over]),
      (``Noel.wp_bind, #[``Noel.FP.coinduct], #[``Noel.lift_bind, ``Noel.FP.over]),
      (``Noel.twp_bind, #[``Noel.FP.induct], #[``Noel.lift_bind, ``Noel.FP.over]),
      (``Noel.liftWP, #[``Noel.Frame.inContext, ``Noel.wp, ``Noel.twp], #[``Noel.FP.over]),
      (``Noel.lift_bind, #[``Noel.wp_bind, ``Noel.twp_bind], #[]),
      (``Noel.lift_subst, #[``Noel.Frame.subst], #[]),
      (``Noel.wp_post_frame, #[``Noel.FP.carriesGreatest, ``Noel.step_post_frame], #[]),
      (``Noel.twp_post_frame, #[``Noel.FP.carriesLeast, ``Noel.step_post_frame], #[])] do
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
        if (`Noel).isPrefixOf (privateToUserName dep) || (`Jingle).isPrefixOf dep then
          todo := dep :: todo
    for dep in required do
      unless seen.contains dep do
        throwError "{root} no longer uses {dep}"
    for dep in forbidden do
      if seen.contains dep then
        throwError "{root} unexpectedly depends on {dep}"
