#import "layout.typ": *
#import "symbols.typ": *

#show: appendix
= Guide to the formalization <declarations>

The tables locate the definitions and proofs in Noel at revision `bd186f9` @noel. Each row gives a section of this article, a module relative to the root in the header and names to search for in that file. For example, look up `stepWP` in #box[`Noel/Program/Step.lean`]. A module may contain several namespaces.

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
  ([@embeddings], "Ghost.Transport", "adjunction, push_update"),
  ([@assertions], "Core.BI", "bi, persistence, basic"),
  ([@indexed], "Core.Fiber", "exists_adj, forall_adj"),
  ([@representable], "Vault.Representation", "iProp, denote"),
  ([@storage], "Vault.Representation", "codec, Storable, exact_iff"),
  ([@storage], "Vault.Storage", "fromBox, pack"),
  ([@receipts], "Ghost.Agreement", "saved_alloc, saved_agree"),
  ([@transformer], "Program.Step", "stepWP, step_mono"),
  ([@transformer], "Program.WP", "wp_unfold, twp_unfold"),
  ([@rules], "Core.FixedPoint", "carriesGreatest, carriesLeast"),
  ([@rules], "Core.Frame", "core, universal"),
  ([@rules], "Program.Rules", "wp_post_frame, twp_bind"),
  ([@adequacy], "Program.Adequacy", "adequacy, total_adequacy"),
  ([@adequacy], "Program.Adequacy", "poolT_append, poolT_to_acc"),
  ([@satisfaction], "Vault.Resource", "Res, Valid"),
  ([@masks], "Vault.Update", "wsat, shift, access"),
  ([@access], "Vault.Invariant", "inv_alloc_from, inv_open"),
  ([@atomic-access], "Program.Rules", "wp_atomic, twp_atomic"),
)

The Lean expressions `codec P c` and `Storable P H` stand for #box[$codec(P,c)$] and #box[$store(P,H)$], respectively.

Start the safety proof at `adequacy`. The proof of strong termination in `total_adequacy` first passes from a single thread to a pool assertion. The append lemma is the key to the fork case. The last implication turns that assertion into accessibility of configurations.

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

The comparison with weak respectfulness in @soundness is a separate verification note supplied with this article. The theorem `compatible_iff_weakRespect` in `docs/ground-up/Respect.lean` checks both implications for the stated translation into the order on assertions. This comparison uses the mathematical definition given in the text. It does not import Paco into Lean.
