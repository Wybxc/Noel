#import "layout.typ": *
#import "symbols.typ": *

#show: appendix
= Guide to the formalization <declarations>

The tables refer to revision `bd186f9` of Noel @noel. Each row pairs a section of the article with a module and the names to look up in that file. For example, `Program.Step` under Noel refers to #box[`Noel/Program/Step.lean`]. A file may contain several namespaces.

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
  ([@transport], "Ghost.Transport", "adjunction, push_update"),
  ([@assertions], "Core.BI", "bi, persistence, basic"),
  ([@indexed], "Core.Fiber", "existsAlong_adj, forallAlong_adj"),
  ([@indexed], "Core.FixedPoint", "greatest_pull, least_pull"),
  ([@representable], "Vault.Representation", "iProp, denote"),
  ([@storage], "Vault.Representation", "codec, Storable, exact_iff"),
  ([@storage], "Vault.Storage", "fromBox, pack"),
  ([@receipts], "Ghost.Agreement", "saved_alloc, saved_agree"),
  ([@transformer], "Program.Step", "stepWP, step_mono"),
  ([@transformer], "Program.WP", "wp_unfold, twp_unfold"),
  ([@frames], "Core.FixedPoint", "carriesGreatest, carriesLeast"),
  ([@frames], "Core.Frame", "core, universal"),
  ([@rules], "Program.Rules", "wp_post_frame, twp_bind"),
  ([@adequacy], "Program.Adequacy", "adequacy, total_adequacy"),
  ([@termination], "Program.Adequacy", "poolT_append, poolT_to_acc"),
  ([@satisfaction], "Vault.Resource", "Res, Valid"),
  ([@masks], "Vault.Update", "wsat, shift, access"),
  ([@access], "Vault.Invariant", "inv_alloc_from, inv_open"),
  ([@atomic-access], "Program.Rules", "wp_atomic, twp_atomic"),
)

The Lean expressions `codec P c` and `Storable P H` stand for #box[$codec(P,c)$] and #box[$store(P,H)$], respectively.

For strong termination, `poolT_append` combines the obligations for the residual thread and its children. The lemma `poolT_to_acc` turns the resulting pool assertion into accessibility of the configuration.

#pagebreak(weak: true)

#index([Noel],
  ([@closure], "Canon.Closure", "seed, bindLayer, sat"),
  ([@soundness], "Canon.Compatibility", "Compatible, Compatible.sound"),
  ([@soundness], "Canon.Soundness", "bindLayer_step, wp_group"),
  ([@hypotheses], "Canon.Hypotheses", "judges, recursive"),
  ([@groups], "Carol.Recursion", "recursive_spec"),
  ([@updates], "Program.Atomic", "update, introduce"),
  ([@triples], "Program.Atomic", "Triple, Triple.sequential"),
  ([@cas-loop], "HeapLang.Modify", "atomic"),
  ([@heap], "Ghost.Heap", "split, alloc, store, free"),
  ([@heap], "HeapLang.PrimitiveLaws", "load, cas, cas_fail"),
  ([@heap], "HeapLang.Adequacy", "safe, total"),
  ([@mechanization], "Carol.Logic", "Logic, LogicFor"),
  ([@questions-open], "Program.Progress", "WeakFair, response"),
)

#v(0.6em)
#index([Examples],
  ([@naming], "HeapLang.Once.Slot", "tryRun_spec, winner"),
  ([@reentry], "HeapLang.Once.Client", "checkBody, worker"),
  ([@traversal], "Map", "linked"),
  ([@clients], "HeapLang.Atomic", "counter_safe, stack_safe"),
  ([@race], "HeapLang.Once", "run, atMostOne"),
  ([@race], "HeapLang.Linked", "slot_safe"),
  ([@linked], "HeapLang.Linked", "combined_spec, combined_safe"),
)

The worker rule in @fig-lean takes its slot interface as a parameter. The proofs of `slot_safe` and `combined_safe` supply a concrete table and heap. The finite execution tests are in `Tests/Execution/Programs.lean`.

In @closure, `sat w B` denotes $G^* (B)$. The file `docs/ground-up/Correspondence.lean` checks the two triples in @slot and their closing argument, the storage formulas, $F$, the interpretation of $wp^hyps$ and its empty case, and the introduction and opening rules for atomic updates.

For the comparison in @respectfulness, `compatible_iff_weakRespect` in `docs/ground-up/Respect.lean` checks both directions of the equivalence. The proof uses the translation of weak respectfulness into the order on assertions given in the text and requires no import of Paco.
