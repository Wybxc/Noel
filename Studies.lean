import Lean.Util.CollectAxioms
import Studies.Modularity.Link
import Studies.Modularity.Limits
import Studies.Modularity.Lock
import Studies.Modularity.Criterion
import Studies.Modularity.Reorder

/-! Optional design studies. The default library imports none of them.
The integration example must continue to exercise all three interfaces. -/
open Lean in
run_cmd do
  let env ← getEnv
  for (n, _) in env.constants do
    if (`Noel.Study).isPrefixOf n then
      for ax in ← collectAxioms n do
        unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
          throwError "{n} uses an unexpected dependency {ax}"

  -- Traverse proof bodies only. Mentioning a dependency in a type is insufficient.
  for (root, required) in #[
      (``Noel.Study.Catalog.closed, #[
        ``Noel.adequacy, ``Noel.Canon.sound, ``Noel.Study.own_alloc,
        ``Noel.Study.publish, ``Noel.Study.Catalog.allocate, ``Noel.Study.unique,
        ``Noel.Study.Catalog.agrees, ``Noel.Study.Catalog.save, ``Noel.Study.Catalog.read,
        ``Noel.Vault.packBox, ``Noel.Vault.Store.install, ``Noel.Vault.Store.access,
        ``Noel.Study.serviceBody, ``Noel.Study.dispatch, ``Noel.Study.traversal,
        ``Noel.Study.absorb]),
      (``Noel.Study.Reorder.install, #[``Noel.Vault.Store.install]),
      (``Noel.Study.Reorder.readCollection, #[``Noel.Study.readInject]),
      (``Noel.Study.checkedClosure, #[``Noel.Study.Compatible.sound,
        ``Noel.Study.Compatible.merge, ``Noel.Canon.bindLayer_step]),
      (``Noel.Study.Lock.runLocked, #[``Noel.Shared.SpinLock.acquire,
        ``Noel.Shared.SpinLock.release]),
      (``Noel.Study.noUnfold, #[``Noel.Study.noExport, ``Noel.adequacy])] do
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
      unless seen.contains dep do throwError "{root} no longer uses {dep}"
    if seen.contains ``Noel.Traversal.traverse_spec then
      throwError "{root} bypasses the implicit-stage map proof"
