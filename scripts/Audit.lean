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
    ``Noel.extends_trans, ``Noel.Assertion.persist,
    ``Noel.Assertion.base, ``Noel.Assertion.ext,
    ``Noel.Assertion.bi, ``Noel.Assertion.basic,
    ``Noel.Vault.denote, ``Noel.Vault.repSep, ``Noel.Vault.repEx,
    ``Noel.Vault.wsat, ``Noel.Vault.Store.updates, ``Noel.Vault.Store.alloc,
    ``Noel.Vault.Store.access, ``Noel.FP.coinduct, ``Noel.FP.induct,
    ``Noel.FP.unfoldGreatest, ``Noel.children_mono,
    ``Noel.step_mono, ``Noel.wp, ``Noel.wp_unfold,
    ``Noel.wp_value, ``Noel.wp_return,
    ``Noel.wp_wand, ``Noel.wp_bind, ``Noel.step_pure, ``Noel.wp_pure_step,
    ``Noel.fupd_wp, ``Noel.wp_atomic,
    ``Noel.wp_cut, ``Noel.wp_seq_cut, ``Noel.wp_frame,
    ``Noel.Canon.sat, ``Noel.Canon.sound, ``Noel.Canon.wp_group,
    ``Noel.Language.Safe, ``Noel.adequacy,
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
