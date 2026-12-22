import Lean.Util.CollectAxioms
import Examples.Directory.Link
import Examples.Shared.LinkedLock
import Examples.Counter
import Examples.Landin
import Examples.Map.Client
import Examples.Once
import Tests.Modularity.Fiber
import Tests.Modularity.Reorder

/-! Check that linking uses the intended public interfaces in proof bodies. -/
open Lean in
run_cmd do
  let env ← getEnv
  -- Traverse proof bodies only. Mentioning a dependency in a type is insufficient.
  for (root, required) in #[
      (``Noel.Cell.nonTail, #[``Noel.Carol.recursive_spec, ``Noel.Cell.nonTailBody]),
      (``Noel.Once.linked, #[
        ``Noel.adequacy, ``Noel.Shared.spawn, ``Noel.Shared.cas, ``Noel.atomic_access, ``Noel.Carol.accessWP,
        ``Noel.Ghost.own_alloc, ``Noel.Ghost.saved_alloc, ``Noel.Ghost.atom_agree,
        ``Noel.Ghost.saved_agree, ``Noel.Ghost.denote_atom, ``Noel.Vault.Store.install,
        ``Noel.Once.Store.take, ``Noel.Once.dispatch, ``Noel.Once.tryRun_spec,
        ``Noel.Once.checkBody, ``Noel.Once.child, ``Noel.Once.parallel,
        ``Noel.Carol.recursive_spec, ``Noel.Canon.sound]),
      (``Noel.Once.atMostOne, #[``Noel.Once.winner, ``Noel.Cell.Memory.exclusive]),
      (``Noel.Registry.Catalog.closed, #[
        ``Noel.adequacy, ``Noel.Canon.sound, ``Noel.Ghost.own_alloc,
        ``Noel.Ghost.saved_alloc, ``Noel.Registry.Catalog.allocate, ``Noel.Ghost.atom_agree,
        ``Noel.Ghost.saved_agree, ``Noel.Registry.Catalog.save, ``Noel.Registry.Catalog.read,
        ``Noel.Vault.fromBox, ``Noel.Vault.Store.install, ``Noel.Vault.Store.access,
        ``Noel.Registry.serviceBody, ``Noel.Registry.dispatch, ``Noel.Traversal.traverse_spec,
        ``Noel.Canon.Hypotheses.absorb]),
      (``Noel.Registry.Reorder.install, #[``Noel.Vault.Store.install]),
      (``Noel.Registry.Reorder.publish, #[``Noel.Ghost.savedPred_alloc, ``Noel.Ghost.denote_atom]),
      (``Noel.Ghost.own_update, #[``Noel.Ghost.SubG.push_update, ``Noel.Ghost.SubG.push_own]),
      (``Noel.Canon.Hypotheses.frame, #[``Noel.Canon.Hypotheses.transport, ``Noel.Canon.Hypotheses.wand]),
      (``Noel.Tests.LibraryFiber.noNegative, #[``Noel.Tests.Uniformity.noExport]),
      (``Noel.Canon.sound, #[``Noel.Canon.Compatible.sound,
        ``Noel.Canon.Compatible.merge, ``Noel.Canon.bindLayer_step]),
      (``Noel.Shared.SpinLock.spinBody, #[``Noel.twp_implies_wp, ``Noel.Shared.SpinLock.tryAcquire]),
      (``Noel.Shared.Counter.snapshot, #[``Noel.Carol.elimAtomicWP, ``Noel.inv_open]),
      (``Noel.Once.run, #[``Noel.Carol.elimBasicViaShift, ``Noel.Ghost.own_alloc, ``Noel.Ghost.saved_alloc]),
      (``Noel.Shared.Counter.mark, #[``Noel.Shared.Counter.spend, ``Noel.Ghost.own_update]),
      (``Noel.Shared.SpinLock.make, #[``Noel.inv_alloc_from, ``Noel.Vault.fromLeft]),
      (``Noel.Shared.SpinLock.release, #[``Noel.atomic_access, ``Noel.Cell.Memory.exclusive]),
      (``Noel.Shared.Landin.fetch, #[``Noel.atomic_access, ``Noel.Carol.accessTWP, ``Noel.inv_open]),
      (``Noel.Shared.Counter.increment, #[``Noel.Carol.loop_spec]),
      (``Noel.Shared.SpinLock.acquire, #[``Noel.Carol.loop_spec]),
      (``Noel.Traversal.copy, #[``Noel.Carol.recursive_spec]),
      (``Noel.Shared.LinkedLock.linked, #[``Noel.Shared.LockClient.invoke,
        ``Noel.Shared.LockClient.register, ``Noel.Cell.nonTail]),
      (``Noel.Shared.LockClient.invoke, #[``Noel.Shared.SpinLock.acquire,
        ``Noel.Shared.SpinLock.release]),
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
