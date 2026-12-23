#import "layout.typ": *
#import "symbols.typ": *

#show: appendix
= Guide to the formalization <declarations>

The tables below index revision `bd186f9` of Noel @noel. Each row links a section of the article to a module and the declarations to look up in that file. For example, `Program.Step` under Noel corresponds to #box[`Noel/Program/Step.lean`]. A single file may contain several namespaces.

#let index(root, ..rows) = {
  set ref(supplement: none)
  set par(first-line-indent: 0pt, justify: false)
  let cells = rows.pos().map(((sect, file, names)) => (
    sect, file, raw(names),
  )).flatten()
  table(
    columns: (auto, 1fr, auto),
    inset: (x,y) => (left: 2pt, right: if x == 0 { 7pt } else { 2pt }, y: 5.1pt), align: (right + horizon, left + horizon, left + horizon),
    stroke: none,
    table.header(table.hline(stroke: 0.55pt), [Section], [Module in #root], [Declarations],
      table.hline(stroke: 0.35pt)),
    ..cells, table.hline(stroke: 0.55pt),
  )
}

#index([Noel],
  ([@algebras], "Core.Resource", "RA, Assertion"),
  ([@banks], "Ghost.Ownership", "own_alloc, own_update"),
  ([@signature], "Ghost.Signature", "Signature, InG"),
  ([@signature], "Vault.Formula", "Formula"),
  ([@assertions], "Core.BI", "bi, persistence, basic"),
  ([@representable], "Vault.Representation", "iProp, denote"),
  ([@storage], "Vault.Representation", "codec, Storable, exact_iff"),
  ([@storage], "Vault.Storage", "fromBox, pack"),
  ([@receipts], "Ghost.Agreement", "saved_alloc, saved_agree"),
  ([@transformer], "Program.Step", "stepWP, step_mono"),
  ([@transformer], "Program.WP", "wp_unfold, twp_unfold"),
  ([@rules], "Program.Rules", "wp_post_frame, twp_bind"),
  ([@adequacy], "Program.Adequacy", "adequacy, total_adequacy"),
  ([@satisfaction], "Vault.Resource", "Res, Valid"),
  ([@masks], "Vault.Update", "wsat, shift, access"),
  ([@access], "Vault.Invariant", "inv_alloc_from, inv_open"),
  ([@atomic-access], "Program.Rules", "wp_atomic, twp_atomic"),
  ([@transport], "Ghost.Transport", "adjunction, push_update"),
  ([@indexed], "Core.Fiber", "existsAlong_adj, forallAlong_adj"),
  ([@indexed], "Core.FixedPoint", "greatest_pull, least_pull"),
  ([@frames], "Core.FixedPoint", "carriesGreatest, carriesLeast"),
  ([@frames], "Core.Frame", "core, universal"),
  ([@termination], "Program.Adequacy", "poolT_append, poolT_to_acc"),
)

In Lean, `codec P c` and `Storable P H` correspond to #box[$codec(P,c)$] and #box[$store(P,H)$], respectively.

In the strong termination proof, `poolT_append` merges the obligations for the residual thread and its children, and `poolT_to_acc` converts the resulting pool assertion into accessibility of the configuration.

#pagebreak(weak: true)

#index([Noel],
  ([@closure], "Canon.Closure", "seed, bindLayer, sat"),
  ([@hypotheses], "Canon.Hypotheses", "judges, recursive"),
  ([@soundness], "Canon.Compatibility", "Compatible, Compatible.sound"),
  ([@soundness], "Canon.Soundness", "bindLayer_step, wp_group"),
  ([@groups], "Carol.Recursion", "recursive_spec"),
  ([@heap], "Ghost.Heap", "split, alloc, store, free"),
  ([@heap], "HeapLang.PrimitiveLaws", "load, cas, cas_fail"),
  ([@heap], "HeapLang.Adequacy", "safe, total"),
  ([@mechanization], "Carol.Logic", "Logic, LogicFor"),
  ([@updates], "Program.Atomic", "update, introduce"),
  ([@triples], "Program.Atomic", "Triple, Triple.sequential"),
  ([@cas-loop], "HeapLang.Modify", "atomic"),
  ([@questions-open], "Program.Progress", "WeakFair, response"),
)

#v(0.6em)
#index([Examples],
  ([@naming], "HeapLang.Once.Slot", "tryRun_spec, winner"),
  ([@traversal], "Map", "linked"),
  ([@reentry], "HeapLang.Once.Client", "checkBody, worker"),
  ([@race], "HeapLang.Once", "run, atMostOne"),
  ([@race], "HeapLang.Linked", "slot_safe"),
  ([@linked], "HeapLang.Linked", "combined_spec, combined_safe"),
  ([@clients], "HeapLang.Atomic", "counter_safe, stack_safe"),
)

The worker rule in @fig-lean takes its slot interface as a parameter, while the proofs of `slot_safe` and `combined_safe` fix the code table and work for any finite initial heap. Finite execution tests are in `Tests/Execution/Programs.lean`.

In @closure, `sat w B` corresponds to $G^* (B)$. The companion file `docs/ground-up/Correspondence.lean` checks the two triples in @slot and their closing argument, the storage formulas, the transformer $F$, the interpretation of $wp^hyps$ and its empty case, and the introduction and opening rules for atomic updates.

For the comparison in @respectfulness, `compatible_iff_weakRespect` in `docs/ground-up/Respect.lean` checks both directions of the equivalence. The proof uses the article's translation of weak respectfulness into the order on assertions and does not import Paco.
