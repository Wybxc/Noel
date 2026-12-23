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

The worker theorem in @fig-lean takes the slot interface as a parameter. The proofs of `slot_safe` and `combined_safe` fix the code table and admit any finite initial heap. In @closure, `sat w B` implements $G^* (B)$.

#pagebreak(weak: true)

== Checking the examples <checking>

*Proof environments.* The typeclass `[LogicFor w]` supplies the hypothesis environment of @hypotheses at a fixed world `w`. The callback contract inside `offer` and the conclusion of @fig-lean use the same instance. This lets one theorem serve both ordinary clients and the mutual recursion of @reentry. Libraries abstracting over the language and model use `[c : Local.Logic]`. At the boundary with adequacy, #box[`closed w =>`] explicitly selects the closed judgment. There is no default closed instance. Local instances can resolve an ambiguity, and the diagnostics and pretty printer help identify the selected environment. The kernel sees an ordinary parameter.

Carol builds on Jingle @jingle, following the Iris Proof Mode @ipm, MoSeL @mosel and Iris in Lean @irislean. The model and the soundness proofs are independent of this tactic layer.

*Linking.* In @linked, the table assigns labels $0$, $1$ and $2$ to recursive copy, the recursive reference and lock acquisition. The slot uses $3$ for the job and $4$ for the worker. The clients in @clients use a table assigning $5$ to increment, $6$ to push and $7$ to pop. An arbitrary table supplies the remaining labels. The stack needs only the heap bank. The counter adds a ghost map of contributions.

*Bounded execution tests.* Starting with an empty heap, `Tests/Execution/Programs.lean` explores every scheduling choice up to a step bound and allocates fresh addresses in order. For the slot race, the tests use inputs $n in \{0,1,2,4\}$, initial data $42$, and bounds of $32+2n$ steps. All 19,751 schedules finish within those bounds, with the parent winning 3,511 times and the child 16,240 times. These are branch counts in a finite search, with no probability distribution attached. In each trace the tests check that only the winner reads the private cell. Two negative tests expose different failures. A worker that reads the slot without clearing it admits two successes, and omitting the job entry causes the winning call to get stuck.

*Companion proofs.* The project workflow @noel replays library, example and test declarations through the Lean kernel and audits their transitive axiom dependencies. The tables index those sources at `bd186f9`. The following four files accompany this article in `docs/ground-up/` and are checked separately.

`Correspondence.lean` checks the triples in @slot, the closing argument, the storage formulas, $F$, $wp^hyps$ and its empty case, and the atomic update rules. In `Hidden.lean`, `pin` proves the conversion in @receipts. The lemmas `storeOccupied` and `storeRow` derive the supported representations, and `installHidden` installs the alternative invariant.

`Respect.lean` proves the equivalence in @respectfulness for the order-theoretic translation of weak respectfulness, without importing Paco. In `Sequencing.lean`, `ordinaryFails` and `bindFailsSaturatedBound` use the same machine. The lemma `combinedBound` proves the bound with the full closure for every world.
