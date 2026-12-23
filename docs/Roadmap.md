# From safety to progress in Noel

A client should be able to strengthen the guarantee of a contract without learning a different assertion language. Noel keeps one resource model, one open one-step transformer and one program semantics for each language. A theorem about executions must specify **what finishes**, **which runs count** and **what the machine can observe**. These choices are independent.

[Design](Design.md) describes the common foundation. [Proof status](ProofStatus.md) distinguishes checked proofs from the obligations below. [The finite experiments](../scripts/progress.py) are executable examples of the distinctions in this document. The [modular library work](ModularLibraries.md#integration-checks) runs alongside this roadmap. It changes how a program selects resources and proves reusable rules while retaining the execution semantics.

## The guarantees

| Goal | Quantification | Proof object | Current state |
|---|---|---|---|
| Concurrent safety | Every finite prefix of every schedule | `wp = ν stepWP` | Checked through [physical adequacy](../Noel/Program/Adequacy.lean), including the [shared lock and CAS counter](Modularity.md). |
| Strong total correctness | No infinite pool execution, including forked work | `twp = μ stepWP` and safety | Checked through `total_adequacy` for a [closed identity call](../Examples/HeapLang/Calls.lean), [dynamic allocation and parallel readers](../Examples/HeapLang/Cells.lean). General total recursion remains open. |
| Fair return of a particular call or main | All admissible maximal runs reach the selected return or an explicitly allowed exit | Safety plus a request-specific progress certificate | Checked conditional rank lemma for one continuously enabled worker on an infinite run. General certification is planned. |
| Every thread eventually returns | For each created thread, eventual return under the stated assumptions | One certificate for each thread and completion policy | Planned. New threads may continue to appear. |
| Reactive liveness | Every issued request eventually receives its matching answer | A family indexed by request identity | A finite server experiment. The running server can satisfy this forever. |
| Weak memory | A language with more observable read outcomes | Views, histories and updated ownership predicates | A two-location executable experiment. No mechanized weak-memory logic yet. |
| Fairness | A restriction on schedules, visibility or environment behavior | Explicit predicates on runs | Weak scheduling fairness and erasure of the selected-thread label are formalized. |

A total claim in this roadmap always names its observation. A main that returns while a detached worker loops can meet fair main return. It fails strong total correctness. A server can meet every response obligation even though its main loop never returns.

## Shared architecture

1. **Core** supplies the complete entailment order, BI and optional modalities. In a context `Γ` a predicate is just `Γ → A`. Substitution includes the parameters of a contract and the value bound by its postcondition. Changing the logical context does not consume a physical step.
2. **Vault** stores representable invariant bodies. It can own a history fragment or the identifier of a promise through the user resource algebra. A semantic WP or a temporal assertion acquires no automatic representation by appearing in a fiber.
3. **Program** interprets the steps of the selected machine. One mask discipline covers the residual expression, its state and its forked children. [WP](../Noel/Program/WP.lean) applies both extremal fixed points to exactly this operator. The two share a [framing proof](Design.md#one-framing-argument-for-both-fixed-points).
4. **Canon** justifies named cyclic specifications. For safety, prove one physical entry step before a recursive edge and discharge the group using the least proof closure and greatest semantic fixed point. For strong termination, use well-founded induction on a measure of the entry and its logical inputs. A call to a member of the same group must decrease the measure. A physical step alone permits divergence.
5. **Carol** uses [one local notation](Carol.md) for safety and total correctness. Both `wp_apply` and `wp_ret` preserve the mode and mask of the goal. Recursive total specifications still need a rule that exposes a decreasing measure as a Lean goal. A safety claim alone cannot establish TWP.

[The HOL transfer plan](HOL.md#next-experiments-and-exit-criteria) starts with domain predicates and Fiber, then moves through indexed updates and fixed points to WP, stored representations and client proofs. The only upstream Lean dependencies of the semantic stack are standard data utilities. IPM, typeclass search and the discrete compatibility interpretation live in [Carol](../Noel/Carol/Bridge.lean).

## Strong total correctness

The fixed-point choice is local. For a monotone `F`, the least fixed point is contained in every pre-fixed family, including its greatest fixed point. Hence `twp_implies_wp`. Both extremal solutions satisfy the same unfolding equation. A safe loop illustrates why choosing the equation alone cannot specify the result. In the [finite language](../scripts/decision.py), 1,408 of 2,304 queries satisfy the greatest solution and 360 satisfy the least.

[Total](../Noel/Program/Adequacy.lean) combines `Safe` with `Acc L.Descends ([e],s)`. The relation places the successor first. The theorem establishes accessibility for every scheduler choice. No finite uniform bound or finite branching hypothesis is part of the statement.

The checked proof in [Adequacy.lean](../Noel/Program/Adequacy.lean) uses a second least fixed point over pools.

1. Pair each expression with its postcondition. `poolF` requires a successor assertion for every possible scheduled transition, with the state and mask restored. `poolT` is its least fixed point.
2. `poolT_append` combines independent pools under arbitrary interleavings. `twp_to_poolT` uses it to combine the residual computation and its children.
3. `poolT_to_acc` turns the pool proof into accessibility of the physical execution. The separate safety proof uses `forgetTotal` and `adequacy` to rule out stuck non-values and check the main result.
4. [The identity call](../Examples/HeapLang/Calls.lean) instantiates the theorem. Next check a decreasing mutually recursive pair, a fork of two terminating calls and a negative example with a divergent child. Scheduling fairness plays no role in this guarantee.

This target is comparable to the least fixed point and strong normalization in Iris-Lean's [total WP](https://github.com/leanprover-community/iris-lean/blob/04b7689c294bb1dd6401e2dd53b337871934ea47/Iris/Iris/ProgramLogic/TotalWeakestPre.lean#L117) and [total adequacy](https://github.com/leanprover-community/iris-lean/blob/04b7689c294bb1dd6401e2dd53b337871934ea47/Iris/Iris/ProgramLogic/TotalAdequacy.lean#L199-L218). Noel does not import those modules.

## What rattle teaches us

In rattle the [call discipline](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/triples/src/Fold.antt#L89-L112) combines a measure with permission to run on. Total code cannot freely [repeat a tree proof](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/triples/src/Triple.antt#L27-L34). A measure controls recursive calls. Its use in the [thread proof](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/sep/src/Adequate/Thread.antt#L431-L470) does not by itself supply scheduling or visibility guarantees.

The [execution conclusions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/sep/src/Conclusion.antt#L80-L110) distinguish `EndsFairly` from `ThreadsReturn`. The [logic notes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/README.md#L137-L151) spell out scheduling, visibility, external responses, setbacks and detached work. Noel takes two design decisions from this distinction. Keep strong TWP available for self-contained terminating programs. For polling and blocking clients, state conditional guarantees over runs with explicit assumptions.

## Fair scheduling and liveness

[Progress.lean](../Noel/Program/Progress.lean) labels a step by the length of its selected prefix. Values stay in their slots and forks append children, so all earlier indices are stable. The theorem `scheduled_iff` proves exact projection and coverage of ordinary pool steps. A scheduler cannot hide a bad branch by choosing a smaller set of labelled steps.

For an infinite run, weak scheduler fairness requires each continuously enabled thread to be selected infinitely often. Intermittent enabledness does not trigger this condition. Strong fairness, if a language needs it, must explicitly use infinitely frequent enabledness. A fair choice of thread also leaves the machine free to choose any transition of that thread.

The checked `Run.response` lemma takes a starting index, a worker, a completion predicate and a natural-number rank. While the request is outstanding, the worker stays enabled. Every step that leaves the request outstanding is non-increasing, and every such step by the worker is strictly decreasing. Weak fairness would produce infinitely many decreases if the request never completed. The proof has no premise about the eventual answer itself. It establishes a conditional property of a given infinite execution.

The next layer will supply the premises of such lemmas from program proofs.

* **Runs.** A maximal execution is either a finite execution with no outgoing transition or an infinite run. Check pending obligations on finite final states explicitly. Exclude stuck executions by safety. In a language with genuine blocking, introduce a machine transition for the scheduler or waiting mechanism with a precise projection, and an explicit global deadlock condition. The current `Safe.progress` requires every non-value to be reducible and therefore cannot silently treat a blocked thread as safe.
* **Assumptions.** Record scheduling, propagation, environment responses and allowed setbacks as separate predicates. Each profile must admit a maximal extension from every reachable prefix in its domain. Otherwise a universal statement about fair runs could hold vacuously. The helper theorem above does not establish existence of a fair schedule.
* **Obligations.** Put the authoritative set of outstanding request identifiers in the closed execution simulation. The client may hold an affine handle. Discarding that handle never erases a debt. Only a matching response or a named cancellation transition can remove the record. Transfers preserve identity and responsibility through calls and forks. Validate every transition against this invariant.
* **Waiting.** Each blocked obligation names its producer or an environment assumption. A wait on another debt must decrease a well-founded level. At a minimal outstanding level, prove either progress by a continuously enabled owner or eventual delivery of the external event. Count permitted retries per request. Unbounded setbacks cannot be hidden in a decreasing-rank argument.
* **Clients.** Expose `request id ⇒ eventually response id`, fair main return and per-thread return as separately named statements. Bind each statement to a safety proof and its assumption profile. A call returning an unrelated identifier does not discharge the obligation.

[Lilo](https://iris-project.org/pdfs/2025-oopsla-lilo.pdf) motivates treating scheduler fairness as proof-relevant in a higher-order concurrent logic. The rank and ledger plan here is a design choice for Noel. It is not a formalization of Lilo's relational logic.

## Weak memory

The first target is a restricted operational machine with per-location write histories and thread views. A write records its timestamp and payload. A view maps each location to the minimal timestamp visible to a thread. A read chooses an allowed timestamp at least as new as its view and advances that component. A release write publishes a view. An acquire that reads it joins the published view into the reader's own. Relaxed observations do not perform the join.

Store histories and the next fresh machine identifier in `Language.State`. Tag the running expression with its machine identifier and keep its view in the state. Allocate fresh child identifiers in the fork transition and initialize their views by the machine's fork policy. The scheduler's list slot is only a scheduling label. This keeps the step relation independent of the embedding pool. Give a returning thread a cleanup transition before it becomes a plain value, so the existing `ofVal` and `toVal` inverse laws stay valid.

Reflect histories and view lower bounds in the user resource. Prove agreement, extension of histories, the release/acquire transfer rule and masking around individual atomic steps. The shared WP quantifies over every permitted observation. Under sequential consistency restrict reads to the latest write. Prove a projection to the sequentially consistent machine for this specialization. [Cosmo](https://iris-project.org/pdfs/2020-icfp-cosmo-final.pdf) is a reference for composing views with higher-level specifications. This roadmap makes no equivalence claim with OCaml, C11 or Rust memory semantics.

The two-location experiment starts with zeroes. One worker writes `data = 1` and then `flag = 1`. Another reads the flag and then the data. It enumerates all six interleavings and all reads allowed by the restricted machine.

| Machine | Can the reader see `(flag, data) = (1, 0)`? |
|---|---|
| Latest write only | No |
| Both accesses to the flag relaxed | Yes |
| Only release or only acquire | Yes |
| A matching release and acquire | No |

Publication is a safety property of an observation. Eventual observation of a write is a separate liveness assumption. In the polling graph a write moves to a hidden state, a propagation event makes it visible and a read completes the request. Thread fairness alone leaves a fair hidden-state loop. Adding propagation fairness rules out that loop. A future operational machine must represent that event explicitly or discharge visibility by a machine theorem.

## Acceptance gates

| Milestone | Evidence required |
|---|---|
| 1. Shared foundation | The semantic import test, proof-mode examples and both framing proofs stay clean. No client has to specify a distance, a later rule, a category or a scheduler to prove a plain WP. |
| 2. Concurrent safety | The counter, lock and [one-shot slot](Once.md) use named resources. Preserve the same [physical safety theorem](../Noel/Program/Adequacy.lean) when adding dynamically allocated cells. |
| 3. Strong termination | Use the checked total bind and adequacy theorems to verify decreasing recursive groups. Check positive and negative pool examples, including a program with unbounded finite execution lengths. |
| 4. Conditional progress | Prove fair-extension existence, finite maximal-run coverage, debt preservation and the waiting rule. Verify a polling handoff and a server that answers requests forever. Reject circular waits. |
| 5. Visibility and composition | Mechanize the two-location example, prove the latest-write projection and verify a fair producer/consumer protocol. Removing the visibility assumption must invalidate its progress proof while preserving safety. |

Stages 3 and 4 share the safety model but have independent acceptance tests. The memory machine can be developed against stage 2. The combined example is the integration gate. Detailed tactic behavior remains adjustable behind these semantic interfaces.
