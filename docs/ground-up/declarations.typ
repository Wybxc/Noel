#import "layout.typ": *
#import "symbols.typ": *

#show: appendix
= Guide to the formalization <declarations>

These tables locate the main declarations in the library and examples at revision `3558109` of Noel @noel. For example, `Program.Step` under Noel refers to #box[`Noel/Program/Step.lean`]. The last column gives names to look up in the file, which may contain several namespaces.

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
  ([@assertions], "Core.BI", "bi, persistence, basic"),
  ([@representable], "Vault.Representation", "iProp, denote"),
  ([@storage], "Vault.Representation", "codec, Storable, exact_iff"),
  ([@storage], "Vault.Storage", "fromBox, pack"),
  ([@satisfaction], "Vault.Resource", "Res, Valid"),
  ([@masks], "Vault.Update", "wsat, shift, access"),
  ([@access], "Vault.Invariant", "inv_alloc_from, inv_open"),
  ([@banks], "Ghost.Ownership", "own_alloc, own_update"),
  ([@receipts], "Ghost.Agreement", "saved_alloc, saved_agree"),
  ([@signature], "Ghost.Signature", "Signature, InG"),
  ([@signature], "Vault.Formula", "Formula"),
  ([@transformer], "Program.Step", "stepWP, step_mono"),
  ([@transformer], "Program.WP", "wp_unfold, twp_unfold"),
  ([@rules], "Program.Rules", "wp_post_frame, twp_bind"),
  ([@atomic-access], "Program.Rules", "wp_atomic, twp_atomic"),
  ([@adequacy], "Program.Adequacy", "adequacy, total_adequacy"),
  ([@transport], "Ghost.Transport", "adjunction, push_update"),
  ([@indexed], "Core.Fiber", "existsAlong_adj, forallAlong_adj"),
  ([@indexed], "Core.FixedPoint", "greatest_pull, least_pull"),
  ([@frames], "Core.FixedPoint", "carriesGreatest, carriesLeast"),
  ([@frames], "Core.Frame", "core, universal"),
  ([@termination], "Program.Adequacy", "poolT_append, poolT_to_acc"),
)

In @storage, #box[$codec(P,c)$] and #box[$store(P,H)$] correspond to the Lean predicates #box[`codec P c`] and #box[`Storable P H`], respectively.

In the proof of strong termination, `poolT_append` combines the obligations for the residual thread and its children. The lemma `poolT_to_acc` then gives accessibility of the physical configuration.

#pagebreak(weak: true)

#index([Noel],
  ([@hypotheses], "Canon.Hypotheses", "judges, recursive"),
  ([@closure], "Canon.Closure", "seed, bindLayer, sat"),
  ([@compatibility], "Canon.Compatibility", "Compatible, Compatible.sound"),
  ([@groups], "Canon.Soundness", "bindLayer_step, wp_group"),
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
  ([@traversal], "Map", "linked"),
  ([@traversal], "Map.Interface", "MapSpec"),
  ([@hypotheses], "Map.Client", "copyBody, copy"),
  ([@naming], "HeapLang.Once.Slot", "tryRun_spec, winner"),
  ([@reentry], "HeapLang.Once.Client", "checkBody, worker"),
  ([@race], "HeapLang.Once", "run, atMostOne"),
  ([@race], "HeapLang.Linked", "slot_safe"),
  ([@mechanization], "HeapLang.Once.Offer", "offer, grant, invoke"),
  ([@linked], "HeapLang.Linked", "combined_spec, combined_safe"),
  ([@clients], "HeapLang.Atomic", "counter_safe, stack_safe"),
)

The theorem in @fig-lean takes the slot interface as a parameter. The proofs of `slot_safe` and `combined_safe` fix the code table and allow any finite initial heap. In @closure, `sat w B` implements the proof closure $G^* (B)$.

#pagebreak(weak: true)

== Lean implementation, examples and validation <checking>

*Proof environments.* The typeclass #box[`[LogicFor w]`] supplies the hypothesis environment of @hypotheses for fixed semantic parameters `w`. In @fig-lean the same instance governs the callback contract in `offer` and the conclusion. This lets the worker theorem accept a verified callback or one of the recursive procedures in @reentry. Libraries that also abstract over the language and model use `[c : Local.Logic]`.

To apply adequacy we select the closed judgment explicitly with #box[`closed w =>`]. There is no default closed instance. Local instances resolve ambiguities, and the diagnostics and pretty printer identify the selected environment. The kernel sees an ordinary parameter.

The proof mode Carol builds on Jingle @jingle and follows the Iris Proof Mode @ipm, MoSeL @mosel and Iris in Lean @irislean. The model and its soundness theorems are independent of this tactic layer.

*Code tables and linking.* In @linked, labels $0$, $1$ and $2$ identify the recursive copier, the recursive reference and lock acquisition. The slot uses $3$ for the job and $4$ for the worker. In @clients, labels $5$, $6$ and $7$ identify increment, push and pop. An arbitrary table supplies the remaining labels. The stack needs only the heap bank. The counter also uses a ghost map to record contributions.

*Bounded execution tests.* Adequacy in @race observes the main thread's return value. To inspect both results, `Tests/Execution/Programs.lean` explores all scheduling choices up to a step bound, starting from an empty heap and allocating fresh addresses in order. For the slot race we take $n in \{0,1,2,4\}$, initial data $42$ and bounds of $32+2n$ steps.

All 19,751 schedules finish within these bounds. The parent wins in 3,511 and the child in 16,240. These counts describe branches of a finite search and carry no probabilistic interpretation. In every trace the tests check that only the winner reads the private cell. Replacing the comparison with a read that leaves the slot occupied admits two successes. Omitting the job entry from the code table causes the winning call to get stuck.

*Companion proofs.* The project workflow @noel replays the library, examples and tests through the Lean kernel and audits their transitive axiom dependencies. We check five companion files in `docs/ground-up/` separately.

`Correspondence.lean` checks the triples in @slot, the closing argument, the storage formulas, $F$, $wp^hyps$ and its empty case, and the atomic update rules. In `Hidden.lean`, `pin` proves the conversion in @hidden. The lemmas `storeOccupied` and `storeRow` derive the representations used by `installHidden` to allocate the alternative invariant.

In `Separation.lean` (@separation), `noCode` excludes every exact denotation, `supported` constructs a representation with persistent evidence and `install` allocates the invariant from $emp$.

`Respect.lean` proves the equivalence in @respectfulness directly from the order-theoretic definition of weak respectfulness. In `Sequencing.lean`, `ordinaryFails` and `bindFailsSaturatedBound` give the two counterexamples on the same machine. The lemma `combinedBound` proves the bound for the full proof closure in every model.
