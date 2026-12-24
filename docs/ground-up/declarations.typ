#import "layout.typ": *
#import "symbols.typ": *

#show: appendix
= Guide to the formalization <declarations>

These tables locate the main declarations in the library and examples at revision `c86decb` of Noel @noel. For example, `Program.Step` under Noel refers to #box[`Noel/Program/Step.lean`]. The last column gives names to look up in the file, which may contain several namespaces.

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
  ([@mechanization], "Carol.Logic", "AssertionLogic, Logic, LogicFor"),
  ([@callback], "Carol.Notation", "triple, totalTriple, atomicTriple"),
  ([@updates], "Program.Atomic", "update, introduce, open_update"),
  ([@triples], "Program.Atomic", "Triple, Triple.sequential"),
  ([@triples], "Program.Atomic", "Triple.single, Triple.reserve"),
  ([@triples], "Carol.Atomic", "Triple.invariant"),
  ([@cas-loop], "HeapLang.Modify", "atomic, atomicSingle"),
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

*Proof environments.* In @fig-lean, `[LogicFor w]` supplies one environment for the contract in `offer` and the final WP (@hypotheses). The worker accepts a verified callback or a member of the recursive group in @reentry. We write #box[`closed w =>`] to select completed WP for adequacy. There is no default. When the choice is ambiguous, a local instance fixes the environment for both elaboration and printing.

Libraries abstract in the language and model use `[c : Local.Logic]`. Its `AssertionLogic` instance supplies weakening, both updates and the laws for quantifiers under the box. For example, #rule-name[box-forall] lets us keep the family of triples as `#IH`. For `f (f x)`, HeapLang also supplies `HasSeq`, including the step from a value into the continuation. A language-independent proof can request this capability explicitly.

Carol builds on Jingle @jingle and follows the Iris Proof Mode @ipm, MoSeL @mosel and Iris in Lean @irislean. The soundness proofs are independent of these tactics.

*Linking.* In @linked, labels $0$ to $4$ denote the copier, recursive reference, lock acquisition, job and worker, respectively. In @clients, labels $5$ to $7$ denote increment, push and pop. Other entries are arbitrary. The stack uses only the heap bank. The counter also needs a ghost map for contributions.

*Execution tests.* Adequacy in @race observes only the main result. To inspect both outcomes, `Tests/Execution/Programs.lean` explores all schedules up to $32+2n$ steps for $n in \{0,1,2,4\}$ with initial data $42$, starting from an empty heap and allocating addresses in order.

All 19,751 schedules finish. The parent wins in 3,511 and the child in 16,240. These counts assign no probabilities. Only the winner reads the private cell in each trace. Replacing the comparison by a read admits two successes. Omitting the job entry makes the winning call get stuck.

*Companion proofs.* CI @noel replays the library, examples and tests through the Lean kernel and audits their transitive axioms. We check six files in `docs/ground-up/` separately. In `BaseRules.lean`, the rules of @fig-base-rules have the same names with underscores in place of hyphens.

In `Correspondence.lean`, `packed` proves the packing equivalence and `validBoxWand` and `atomicAsAssertion` characterize validity of both kinds of triple. The file also checks $F$, $wp^hyps$, #rule-name[open-assume], both instances of #rule-name[wp-cut], the primitive rules in @fig-heap, the slot triples and both atomic update rules.

In `Hidden.lean`, `pin` proves the conversion in @hidden. The representations from `storeOccupied` and `storeRow` justify `installHidden`. In `Separation.lean` (@separation), `noCode` rules out an exact formula, `supported` supplies a representation and `install` allocates the invariant from $emp$.

`Respect.lean` proves the equivalence in @respectfulness. In `Sequencing.lean`, `ordinaryFails` and `bindFailsSaturatedBound` give both counterexamples on one machine. The lemma `combinedBound` proves the bound for the full proof closure in every model.
