import Lean.Util.CollectAxioms
import LaterFree
import Examples
import Tests

/-! Print transitive dependencies of the public checkpoints. Check the
name of every axiom in the project namespaces, including generated names. -/
open Lean in
run_cmd do
  let env ← getEnv
  let checkpoints := #[
    ``LaterFree.extends_trans, ``LaterFree.Assertion.persist,
    ``LaterFree.Assertion.base, ``LaterFree.Assertion.ext,
    ``LaterFree.Assertion.bi, ``LaterFree.Assertion.basic,
    ``LaterFree.Vault.denote, ``LaterFree.Vault.repSep, ``LaterFree.Vault.repEx,
    ``LaterFree.Vault.wsat, ``LaterFree.Store.updates, ``LaterFree.Store.alloc,
    ``LaterFree.Store.access, ``LaterFree.FP.coinduct, ``LaterFree.FP.induct,
    ``LaterFree.FP.unfoldGreatest, ``LaterFree.children_mono,
    ``LaterFree.step_mono, ``LaterFree.wp, ``LaterFree.wp_unfold,
    ``LaterFree.wp_value, ``LaterFree.wp_return,
    ``LaterFree.wp_wand, ``LaterFree.wp_bind, ``LaterFree.step_pure, ``LaterFree.wp_pure_step,
    ``LaterFree.fupd_wp, ``LaterFree.wp_atomic,
    ``LaterFree.wp_cut, ``LaterFree.wp_seq_cut, ``LaterFree.wp_frame,
    ``LaterFree.Group.sat, ``LaterFree.Group.sound, ``LaterFree.wp_group,
    ``LaterFree.Language.Safe, ``LaterFree.adequacy,
    ``LaterFree.Examples.Maps, ``LaterFree.Examples.twiceUnder,
    ``LaterFree.Examples.twice, ``LaterFree.Examples.twice_frame,
    ``LaterFree.Examples.fromStoredData, ``LaterFree.Examples.returns, ``Probe.noLoeb,
    ``LaterFree.Cell.sequencing, ``LaterFree.Cell.entry, ``LaterFree.Cell.unresolved,
    ``LaterFree.Cell.client, ``LaterFree.Cell.identity, ``LaterFree.Cell.linked,
    ``LaterFree.Cell.nonTailBody, ``LaterFree.Cell.nonTail,
    ``LaterFree.Concrete.start_valid, ``LaterFree.Concrete.resource,
    ``LaterFree.Concrete.masks, ``LaterFree.Concrete.store_valid,
    ``LaterFree.Concrete.start_pool, ``LaterFree.Cell.memory, ``LaterFree.Cell.closed]
  for (n, _) in env.constants do
    if (`LaterFree).isPrefixOf n || (`Probe).isPrefixOf n then
      for ax in ← collectAxioms n do
        unless #[`propext, `Quot.sound, `Classical.choice, `sorryAx].contains ax do
          throwError "{n} uses an unexpected dependency {ax}"
  for n in checkpoints do
    let axs ← collectAxioms n
    let state := if axs.contains `sorryAx then "pending" else "clean"
    IO.println s!"audit {state} {n} {axs}"
