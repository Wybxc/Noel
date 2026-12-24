import Lean.Util.CollectAxioms
import Examples.Directory.Link
import Examples.HeapLang.Recursion
import Examples.HeapLang.Calls
import Examples.Map.Client
import Examples.HeapLang.Linked
import Examples.HeapLang.Atomic
import Examples.HeapLang.Cells
import Tests.Modularity.Fiber
import Tests.Modularity.Reorder
import Tests.Ownership
import Tests.Storage

/-! Check that linking uses the intended public interfaces in proof bodies. -/
open Noel.Carol Noel.Carol.Local Lean in
run_cmd Elab.Command.liftTermElabM do
  -- The same notation can describe an open or a completed contract.
  -- Inspect the binder of each public law before reducing abbreviations.
  for law in #[
      ``Noel.HeapLang.Modify.checkBody, ``Noel.HeapLang.Copy.checkBody, ``Noel.HeapLang.Landin.applyLoaded,
      ``Noel.HeapLang.Landin.checkBody, ``Noel.HeapLang.SpinLock.spinBody,
      ``Noel.HeapLang.Lock.invoke, ``Noel.HeapLang.Once.tryRun_spec,
      ``Noel.HeapLang.Once.checkBody, ``Noel.HeapLang.Recursion.nonTailBody, ``Noel.Traversal.copyBody,
      ``Noel.Registry.dispatch, ``Noel.Registry.serviceBody, ``Noel.HeapLang.Landin.ReturnsZero,
      ``Noel.Tests.Storage.installFamily, ``Noel.Tests.Storage.replaceFamily] do
    Meta.forallTelescope (← getConstInfo law).type fun xs result => do
      let envs ← xs.filterM fun x => do
        return (← x.fvarId!.getDecl).binderInfo.isInstImplicit &&
          (← Meta.inferType x).isAppOf ``Noel.Carol.LogicFor
      unless envs.size == 1 && !result.isAppOf ``Noel.Carol.closedIn do
        throwError "{law} must take exactly one implicit program environment"
  for law in #[
      ``Noel.HeapLang.Stack.run, ``Noel.HeapLang.Counter.worker,
      ``Noel.HeapLang.Copy.copy, ``Noel.HeapLang.Landin.call, ``Noel.HeapLang.SpinLock.acquire,
      ``Noel.HeapLang.Once.worker, ``Noel.HeapLang.Recursion.nonTail, ``Noel.Traversal.copy, ``Noel.Registry.service,
      ``Noel.HeapLang.Calls.identity, ``Noel.HeapLang.Calls.identityTotal,
      ``Noel.Carol.loop_spec, ``Noel.Carol.recursive_spec] do
    Meta.forallTelescope (← getConstInfo law).type fun xs result => do
      unless result.isAppOf ``Noel.Carol.closedIn do throwError "{law} lost its closed boundary"
      for x in xs do
        if (← Meta.inferType x).isAppOf ``Noel.Carol.LogicFor then
          throwError "{law} captured an outer environment"
  for name in #[``Noel.Traversal.MapSpec, ``Noel.HeapLang.Copy.MapSpec] do
    let some spec := (← getConstInfo name).value? | throwError "Missing {name}"
    Meta.lambdaTelescope spec fun _ body => do
      unless body.isForall && body.binderInfo.isInstImplicit &&
          body.bindingDomain!.isAppOf ``Noel.Carol.LogicFor do
        throwError "MapSpec must quantify over the caller's assumptions"

  -- Check the visible type. Synthesized BI instances legitimately refer to
  -- the model, so traversing all implicit arguments would reject every law.
  let exposed := fun (root : Name) => withOptions (fun o => pp.fullNames.set o true) do
    let stx ← PrettyPrinter.delab (← getConstInfo root).type
    return fun (dep : Name) =>
      (stx.raw.find? fun node => node.isIdent && node.getId == dep).isSome
  -- Positive control: a representation theorem really does expose codes.
  unless (← exposed ``Noel.Storable.ofCode) ``Noel.Vault.Formula do
    throwError "Expected an explicit code parameter in Storable.ofCode"
  for root in #[
      ``Noel.Ghost.own, ``Noel.Ghost.own_alloc, ``Noel.Ghost.own_op, ``Noel.Ghost.own_update,
      ``Noel.Ghost.own_alloc_with, ``Noel.Ghost.own_update_with, ``Noel.Ghost.own_agree,
      ``Noel.Ghost.saved, ``Noel.Ghost.savedPred_alloc, ``Noel.Ghost.saved_agree,
      ``Noel.inv, ``Noel.inv_alloc, ``Noel.inv_alloc_from, ``Noel.inv_open,
      ``Noel.HeapLang.SpinLock.isLock, ``Noel.HeapLang.SpinLock.acquire, ``Noel.HeapLang.SpinLock.release,
      ``Noel.HeapLang.Lock.invoke, ``Noel.HeapLang.Once.offer, ``Noel.HeapLang.Once.tryRun_spec,
      ``Noel.HeapLang.Copy.MapSpec, ``Noel.HeapLang.Copy.checkBody, ``Noel.HeapLang.Landin.ReturnsZero,
      ``Noel.Examples.twice, ``Noel.Traversal.copyBody, ``Noel.Traversal.copy,
      ``Noel.Traversal.MapSpec, ``Noel.Registry.dispatch, ``Noel.Registry.Transition.edge,
      ``Noel.Tests.Ownership.publish, ``Noel.Tests.Ownership.advance,
      ``Noel.Tests.Storage.installFamily, ``Noel.Tests.Storage.replaceFamily] do
    let uses ← exposed root
    for dep in #[``Noel.Vault.Formula, ``Noel.Vault.Res, ``Noel.Vault.denote, ``Noel.Vault.codeOf,
        ``Noel.Vault.codec, ``Noel.Vault.Store, ``Noel.Ghost.SubG, ``Noel.Ghost.component,
        ``Noel.Canon.sat, ``Noel.Canon.seed, ``Noel.FP.greatest, ``Noel.FP.least,
        ``Noel.Canon.Hypotheses, ``Noel.Carol.Local.ofWorld, ``Noel.Carol.closedIn,
        ``Noel.OrderOps.entails, ``Noel.MaskedUpdate.shift, ``Noel.BasicUpdate.upd] do
      if uses dep then throwError "The type of {root} exposes {dep}"

open Lean in
run_cmd do
  let env ← getEnv
  -- Traverse proof bodies only. Mentioning a dependency in a type is insufficient.
  for (root, required) in #[
      (``Noel.HeapLang.CAS.counter_safe, #[
        ``Noel.HeapLang.Counter.worker, ``Noel.HeapLang.Counter.mark,
        ``Noel.HeapLang.Counter.spend, ``Noel.Ghost.Heap.store, ``Noel.Ghost.Heap.lookup,
        ``Noel.Atomic.Triple.invariant, ``Noel.Atomic.introduce, ``Noel.HeapLang.Modify.atomic,
        ``Noel.HeapLang.spawn, ``Noel.adequacy]),
      (``Noel.HeapLang.CAS.stack_safe, #[
        ``Noel.HeapLang.Stack.producer, ``Noel.HeapLang.Stack.consumer, ``Noel.Atomic.Triple.invariant,
        ``Noel.HeapLang.Modify.atomic, ``Noel.inv_open, ``Noel.HeapLang.spawn, ``Noel.adequacy]),
      (``Noel.HeapLang.Stack.roundtrip, #[``Noel.Atomic.Triple.sequential]),
      (``Noel.HeapLang.Modify.atomicSingle, #[
        ``Noel.HeapLang.Modify.atomic, ``Noel.Atomic.Triple.reserve, ``Noel.Atomic.update_frame]),
      (``Noel.Atomic.Triple.invariant, #[``Noel.Atomic.Triple.weakenInner, ``Noel.Atomic.update_inner]),
      (``Noel.HeapLang.Modify.atomic, #[
        ``Noel.HeapLang.Modify.sample, ``Noel.HeapLang.Modify.attempt, ``Noel.Atomic.open_update,
        ``Noel.twp_atomic, ``Noel.HeapLang.cas, ``Noel.HeapLang.cas_fail,
        ``Noel.Carol.loop_spec, ``Noel.Canon.sound]),
      (``Noel.HeapLang.Linked.combined_safe, #[
        ``Noel.HeapLang.Copy.copy, ``Noel.HeapLang.Copy.traverse_spec,
        ``Noel.HeapLang.Landin.applyLoaded, ``Noel.HeapLang.Landin.realize,
        ``Noel.HeapLang.SpinLock.acquire, ``Noel.HeapLang.SpinLock.release,
        ``Noel.HeapLang.Lock.callback, ``Noel.HeapLang.Once.checkBody,
        ``Noel.HeapLang.Once.Store.take, ``Noel.HeapLang.Once.invoke,
        ``Noel.HeapLang.alloc, ``Noel.HeapLang.load, ``Noel.HeapLang.store,
        ``Noel.HeapLang.cas, ``Noel.HeapLang.cas_fail, ``Noel.HeapLang.spawn,
        ``Noel.Canon.sound, ``Noel.Ghost.saved_agree, ``Noel.Vault.Store.install,
        ``Noel.HeapLang.safe, ``Noel.adequacy]),
      (``Noel.HeapLang.Cells.parallel_total, #[``Noel.twp_fork, ``Noel.total_adequacy,
        ``Noel.HeapLang.split_read, ``Noel.Ghost.Heap.split]),
      (``Noel.HeapLang.Once.atMostOne, #[``Noel.HeapLang.Once.winner, ``Noel.Ghost.saved_agree,
        ``Noel.HeapLang.pointsTo_distinct]),
      (``Noel.HeapLang.Recursion.nonTail, #[``Noel.Carol.recursive_spec, ``Noel.HeapLang.Recursion.nonTailBody]),
      (``Noel.HeapLang.Calls.safeCalls, #[``Noel.Examples.twice, ``Noel.HeapLang.Calls.identity, ``Noel.adequacy]),
      (``Noel.HeapLang.Calls.totalIdentity, #[``Noel.HeapLang.Calls.identityTotal, ``Noel.total_adequacy]),
      (``Noel.HeapLang.Linked.slot_safe, #[
        ``Noel.atomic_access, ``Noel.Carol.accessWP, ``Noel.Ghost.saved_alloc, ``Noel.Ghost.own_agree,
        ``Noel.Ghost.saved_agree, ``Noel.Ghost.denote_atom, ``Noel.Vault.Store.install,
        ``Noel.HeapLang.Once.Store.take, ``Noel.HeapLang.Once.invoke, ``Noel.HeapLang.Once.tryRun_spec,
        ``Noel.HeapLang.Once.checkBody, ``Noel.HeapLang.Once.child, ``Noel.HeapLang.Once.parallel,
        ``Noel.Carol.recursive_spec, ``Noel.Canon.sound]),
      (``Noel.Registry.Catalog.linked, #[
        ``Noel.adequacy, ``Noel.Canon.sound, ``Noel.Ghost.own_alloc,
        ``Noel.Ghost.saved_alloc, ``Noel.Registry.Catalog.allocate, ``Noel.Ghost.own_agree,
        ``Noel.Ghost.saved_agree, ``Noel.Registry.Catalog.save, ``Noel.Registry.Catalog.read,
        ``Noel.Vault.fromBox, ``Noel.Vault.Store.install, ``Noel.Vault.Store.access,
        ``Noel.Registry.serviceBody, ``Noel.Registry.dispatch, ``Noel.Traversal.traverse_spec,
        ``Noel.Canon.Hypotheses.absorb]),
      (``Noel.Registry.Reorder.install, #[``Noel.Vault.Store.install]),
      (``Noel.Registry.Reorder.publish, #[``Noel.Ghost.savedPred_alloc, ``Noel.Ghost.denote_atom]),
      (``Noel.Ghost.own_alloc, #[``Noel.Ghost.own_alloc_with_from]),
      (``Noel.Ghost.saved_alloc, #[``Noel.Ghost.own_alloc_with_from]),
      (``Noel.Ghost.saved_agree, #[``Noel.Ghost.own_agree]),
      (``Noel.Ghost.own_update, #[``Noel.Ghost.own_update_with,
        ``Noel.Ghost.SubG.push_update, ``Noel.Ghost.SubG.push_own]),
      (``Noel.Tests.Storage.installFamily, #[``Noel.inv_alloc_from, ``Noel.Vault.fromAllEx,
        ``Noel.Vault.combine, ``Noel.Vault.fromBox]),
      (``Noel.Tests.Storage.replaceFamily, #[``Noel.inv_open]),
      (``Noel.Tests.Ownership.framed, #[``Noel.Ghost.own_update_with, ``Noel.Ghost.own_storable]),
      (``Noel.Canon.Hypotheses.frame, #[``Noel.Canon.Hypotheses.transport, ``Noel.Canon.Hypotheses.wand]),
      (``Noel.Tests.LibraryFiber.noNegative, #[``Noel.Tests.Uniformity.noExport]),
      (``Noel.Canon.sound, #[``Noel.Canon.Compatible.sound,
        ``Noel.Canon.Compatible.merge, ``Noel.Canon.bindLayer_step]),
      (``Noel.HeapLang.SpinLock.spinBody, #[``Noel.twp_implies_wp, ``Noel.HeapLang.SpinLock.tryAcquire]),
      (``Noel.HeapLang.Counter.allocate, #[``Noel.Ghost.own_alloc, ``Noel.Ghost.Heap.alloc]),
      (``Noel.HeapLang.Once.run, #[``Noel.Carol.elimBasicViaShift, ``Noel.Ghost.saved_alloc]),
      (``Noel.HeapLang.Counter.mark, #[``Noel.HeapLang.Counter.spend, ``Noel.Ghost.own_update]),
      (``Noel.HeapLang.SpinLock.make, #[``Noel.inv_alloc_from, ``Noel.Vault.storeOr, ``Noel.Vault.combine]),
      (``Noel.HeapLang.SpinLock.release, #[``Noel.atomic_access, ``Noel.HeapLang.pointsTo_split]),
      (``Noel.HeapLang.Landin.fetch, #[``Noel.atomic_access, ``Noel.Carol.accessTWP, ``Noel.inv_open]),
      (``Noel.HeapLang.SpinLock.acquire, #[``Noel.Carol.loop_spec]),
      (``Noel.Traversal.copy, #[``Noel.Carol.recursive_spec]),
      (``Noel.HeapLang.Linked.lock_safe, #[``Noel.HeapLang.Lock.invoke, ``Noel.HeapLang.Lock.callback]),
      (``Noel.HeapLang.Lock.invoke, #[``Noel.HeapLang.SpinLock.acquire, ``Noel.HeapLang.SpinLock.release]),
      (``Noel.Tests.Uniformity.noUnfold, #[``Noel.Tests.Uniformity.noExport, ``Noel.adequacy])] do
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
        if (`Noel).isPrefixOf (privateToUserName dep) then todo := dep :: todo
    for dep in required do
      unless seen.contains dep do throwError "{root} no longer uses {dep}"
