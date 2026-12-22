import Lean.Util.CollectAxioms
import Noel
import Examples
import Tests

/-! Print transitive dependencies of the public checkpoints. Check the
name of every axiom in the project namespaces, including generated names. -/
open Lean in
run_cmd do
  let env ← getEnv
  let checkpoints := #[
    ``Noel.Canon.assumeEntry, ``Noel.Canon.callbacks, ``Noel.Canon.Stage.known,
    ``Noel.Traversal.entry, ``Noel.Traversal.MapSpec, ``Noel.Traversal.copyBody,
    ``Noel.Tests.Stage.closed, ``Noel.Canon.recursive, ``Noel.Canon.Stage.seqCut,
    ``Noel.Traversal.traverse_spec, ``Noel.Traversal.ordinary, ``Noel.Traversal.copy,
    ``Noel.Traversal.linked,
    ``Noel.Vault.packBox, ``Noel.Vault.packSep, ``Noel.Vault.Store.token_persistent,
    ``Noel.wp_access, ``Noel.Shared.primitive, ``Noel.Shared.SpinLock.takeStep,
    ``Noel.Shared.SpinLock.putStep, ``Noel.Vault.Store.install, ``Noel.Vault.Store.atomic,
    ``Noel.Tests.Storage.callback, ``Noel.Shared.read, ``Noel.Shared.write, ``Noel.Shared.cas,
    ``Noel.Shared.openAtomic, ``Noel.Shared.SpinLock.make, ``Noel.Shared.SpinLock.tryAcquire,
    ``Noel.Shared.SpinLock.spinBody, ``Noel.Shared.SpinLock.acquire,
    ``Noel.Shared.SpinLock.release, ``Noel.Shared.LockClient.roundTrip,
    ``Noel.Shared.LockClient.register, ``Noel.Shared.LockClient.invoke,
    ``Noel.Vault.storableRep, ``Noel.Shared.userRA, ``Noel.Shared.casAtomic,
    ``Noel.Shared.splitOwn, ``Noel.Shared.safe, ``Noel.Shared.Landin.applyLoaded,
    ``Noel.Shared.Landin.representable, ``Noel.Shared.Landin.install,
    ``Noel.Shared.Landin.readCell, ``Noel.Shared.Landin.fetch, ``Noel.Shared.Landin.checkBody,
    ``Noel.Shared.Landin.call, ``Noel.Shared.Landin.realize, ``Noel.Shared.Landin.loadCallback,
    ``Noel.Shared.Landin.run, ``Noel.Shared.Landin.closed, ``Noel.Shared.Landin.linked,
    ``Noel.Shared.initWord, ``Noel.Vault.repToken,
    ``Noel.wp_fork, ``Noel.Shared.Counter.mark, ``Noel.Vault.Store.share,
    ``Noel.Vault.Store.atomicInv, ``Noel.Shared.spawn, ``Noel.Shared.Counter.checkBody,
    ``Noel.Shared.Counter.increment, ``Noel.Shared.Counter.make, ``Noel.Shared.Counter.readRow,
    ``Noel.Shared.Counter.snapshot, ``Noel.Shared.Counter.casRow, ``Noel.Shared.Counter.attempt,
    ``Noel.Shared.Counter.worker, ``Noel.Shared.Counter.child, ``Noel.Shared.Counter.parallel,
    ``Noel.Shared.Counter.splitInitial, ``Noel.Shared.Counter.run, ``Noel.Shared.Counter.linked,
    ``Noel.Shared.Counter.valid, ``Noel.Tests.Modularity.wrongBase,
    ``Noel.Tests.Modularity.missingChild, ``Noel.Tests.Modularity.stuckChild,
    ``Noel.Tests.Execution.moves, ``Noel.Tests.Execution.cycle, ``Noel.Tests.Execution.choices,
    ``Noel.Tests.Execution.explore, ``Noel.Tests.Execution.Map.advance,
    ``Noel.Tests.Execution.Map.run, ``Noel.Tests.Execution.Map.trees,
    ``Noel.Tests.Execution.Map.shape,
    ``Noel.extends_trans, ``Noel.Assertion.persist,
    ``Noel.Assertion.base, ``Noel.Assertion.ext,
    ``Noel.Assertion.complete, ``Noel.Assertion.bi, ``Noel.Assertion.basic,
    ``Noel.Assertion.persistence, ``Noel.Fiber.bi, ``Noel.Fiber.classify,
    ``Noel.Fiber.pull_comp, ``Noel.Fiber.pull_binary,
    ``Noel.Fiber.exists_adj, ``Noel.Fiber.forall_adj, ``Noel.Fiber.equal_adj,
    ``Noel.Fiber.exists_bc, ``Noel.Fiber.forall_bc, ``Noel.Fiber.equal_bc,
    ``Noel.Frame.subst, ``Noel.Frame.contextual_frame, ``Noel.wp_contextual_frame,
    ``Noel.Tests.wipe_strict, ``Noel.Frame.strong, ``Noel.Frame.refines, ``Noel.Frame.universal,
    ``Noel.Frame.fixed_iff, ``Noel.Frame.idempotent, ``Noel.wp_subst, ``Noel.wp_frame_core,
    ``Noel.Fiber.forall_mono, ``Noel.Fiber.exists_mono, ``Noel.Fiber.existsAlong_graph,
    ``Noel.Fiber.existsAlong_adj, ``Noel.Fiber.forallAlong_adj,
    ``Noel.FP.least_pull, ``Noel.FP.greatest_pull, ``Noel.FP.over_at, ``Noel.FP.over_subst,
    ``Noel.Tests.Indexed.lost_edge_least, ``Noel.Tests.Indexed.lost_edge_greatest,
    ``Noel.FP.carriesLeast, ``Noel.FP.carriesGreatest, ``Noel.step_post_frame,
    ``Noel.wp_post_frame, ``Noel.twp_post_frame, ``Noel.twp_wand, ``Noel.twp_frame,
    ``Noel.twp_frame_core, ``Noel.Examples.framed, ``Noel.Examples.totalFramed,
    ``Noel.FP.unfoldLeast, ``Noel.FP.leastBelowGreatest,
    ``Noel.twp_unfold, ``Noel.twp_value, ``Noel.twp_implies_wp,
    ``Noel.twp_pure_step, ``Noel.twp_return, ``Noel.Cell.identityTotal,
    ``Noel.Carol.bridge, ``Noel.Carol.basic, ``Noel.Carol.masked, ``Noel.Tests.BI.swap,
    ``Noel.Vault.Rep.transport, ``Noel.Vault.inv_transport, ``Noel.Tests.Indirection.rewriteSaved,
    ``Noel.Tests.Indirection.savedContract, ``Noel.Tests.Indirection.subst,
    ``Noel.Tests.storedContract, ``Noel.Vault.denote, ``Noel.Vault.repSep, ``Noel.Vault.repEx,
    ``Noel.Fiber.Update.world, ``Noel.Fiber.Update.basic_world, ``Noel.Fiber.Update.point,
    ``Noel.Fiber.masked, ``Noel.Fiber.mask_frame, ``Noel.Fiber.mask_subset,
    ``Noel.Vault.Store.indexed, ``Noel.Vault.Store.indexed_eq, ``Noel.Vault.Store.shift_eq,
    ``Noel.Vault.Store.restrictMask, ``Noel.Vault.Store.extendMask, ``Noel.Tests.Updates.swap,
    ``Noel.Tests.Updates.reserve, ``Noel.Tests.Updates.changes,
    ``Noel.Vault.wsat, ``Noel.Vault.Store.updates, ``Noel.Vault.Store.alloc,
    ``Noel.Vault.Store.access, ``Noel.FP.coinduct, ``Noel.FP.induct,
    ``Noel.FP.unfoldGreatest, ``Noel.children_mono,
    ``Noel.Fiber.Lifting.point, ``Noel.Fiber.Lifting.mono, ``Noel.Fiber.Lifting.frame,
    ``Noel.Fiber.Equation.interpret_subst, ``Noel.Fiber.Equation.interpret_at,
    ``Noel.Fiber.Equation.lifting, ``Noel.Fiber.Equation.eval_eq,
    ``Noel.Step.moving_mono, ``Noel.stepWP_eq, ``Noel.programLift, ``Noel.lift_value,
    ``Noel.step_mono, ``Noel.wp, ``Noel.wp_unfold, ``Noel.twp, ``Noel.wp_eq, ``Noel.twp_eq,
    ``Noel.contextual_at, ``Noel.Canon.seed, ``Noel.Canon.bindLayer,
    ``Noel.Tests.Lifting.swap, ``Noel.Tests.Lifting.frame, ``Noel.Tests.Lifting.values,
    ``Noel.Tests.Lifting.future, ``Noel.lift_bind, ``Noel.twp_bind,
    ``Noel.wp_value, ``Noel.wp_return,
    ``Noel.wp_wand, ``Noel.wp_bind, ``Noel.step_pure, ``Noel.wp_pure_step,
    ``Noel.fupd_wp, ``Noel.wp_atomic,
    ``Noel.wp_cut, ``Noel.wp_seq_cut, ``Noel.wp_frame,
    ``Noel.Canon.sat, ``Noel.Canon.sound, ``Noel.Canon.wp_group,
    ``Noel.Language.Safe, ``Noel.adequacy, ``Noel.Language.Total, ``Noel.forgetTotal,
    ``Noel.total_adequacy, ``Noel.Language.scheduled_iff, ``Noel.Language.Run.WeakFair,
    ``Noel.Language.Run.response, ``Noel.Cell.totalIdentity,
    ``Noel.Examples.Maps, ``Noel.Examples.twiceUnder,
    ``Noel.Examples.twice, ``Noel.Examples.twice_frame,
    ``Noel.Examples.fromStoredData, ``Noel.Examples.returns, ``Noel.Tests.BI.noLoeb,
    ``Noel.Cell.sequencing, ``Noel.Cell.entry, ``Noel.Cell.unresolved,
    ``Noel.Cell.client, ``Noel.Cell.identity, ``Noel.Cell.linked,
    ``Noel.Cell.nonTailBody, ``Noel.Cell.nonTail,
    ``Noel.Vault.start_valid, ``Noel.Vault.resource,
    ``Noel.Vault.masks, ``Noel.Vault.store_valid,
    ``Noel.Vault.start_pool, ``Noel.Cell.memory, ``Noel.Cell.closed]
  for (n, _) in env.constants do
    if (`Noel).isPrefixOf n then
      for ax in ← collectAxioms n do
        unless #[`propext, `Quot.sound, `Classical.choice, `sorryAx].contains ax do
          throwError "{n} uses an unexpected dependency {ax}"
  for n in checkpoints do
    let axs ← collectAxioms n
    let state := if axs.contains `sorryAx then "pending" else "clean"
    IO.println s!"audit {state} {n} {axs}"
