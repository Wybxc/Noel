# Proof status

The [Lean workflow](../.github/workflows/ci.yml) builds the library, runs the test suite, replays declarations with the Lean kernel and checks transitive axioms. The [latest runs](https://github.com/Wybxc/Noel/actions/workflows/ci.yml) report the results for each revision.

## Reading a result

A successful axiom audit rules out dependencies on `sorryAx` in the audited modules. A theorem can still have premises. For example, `wp_unfold` assumes a BI and masked updates, and `fromStoredData` requires a realization proof from its caller. Read the theorem statement to see which obligations a client inherits.

The finite [decision](../Tests/Decision.lean), [scheduling](../Tests/Progress.lean) and [execution](../Tests/Execution/Programs.lean) tests check specific computations during elaboration. Only the general theorems below quantify over arbitrary executions.

## What already has proofs

* [Resource semantics](../Noel/Core/Resource.lean) defines a unital discrete RA interface, extension, the valid carrier and increasing assertions. Reflexivity and transitivity of extension and preservation of increasingness are proved. The fields of `RA` are specifications for each algebra.
* [Native BI](../Noel/Core/BI.lean) proves the resource interpretation of the complete order, both residuals, the separating monoid, persistence, weakening and basic updates. [Noel.BI](../Noel/Core/BI/Base.lean) extends Jingle's BI and re-exports its generic laws. [Name checks](../Tests/BI.lean) guard against duplicate proofs. [Dependency checks](../Tests/Boundary.lean) verify that fixed points, indexed bounds, storage and program rules use the shared declarations. The audit covers extensionality and independent basic and masked update clients.
* [Fibered predicates](../Noel/Core/Fiber.lean) prove pointwise BI, classification, substitution, three adjunctions and their base-change laws. The frame-preserving core has checked strength, refinement, universality and idempotence proofs. The ordinary frame and wand rules, their TWP counterparts, and removal of the frame quantifier for each WP are checked. Contextual framing permits a frame that depends on the current parameter. [The wipe test](../Tests/Fiber.lean) proves that framing strictly changes a transformer that erases an owned resource.
* [World updates](../Noel/Core/Update.lean) establish composition, framing and basic-to-world lifting. [Parameterized updates](../Noel/Core/Mask.lean) also support varying mask pairs. [The store](../Noel/Vault/Update.lean) proves the two mask-specific laws, giving a checked `Store.updates` for any supplied store. `Store.access` opens a represented row for one step with a linear close wand using lookup, the mask split, and the two exclusivity laws. `Store.alloc` chooses a fresh name against the finite supports of the frame, extends the authoritative table, and installs the closed row. `atomic_access` consumes the closing wand in the same physical atomic step.
* [Fixed points](../Noel/Core/FixedPoint.lean) defines both extrema in entailment order. It proves induction, coinduction, unfolding for both fixed points and the comparison of the least and greatest solutions. These results require only a complete order.
* [Storage](../Noel/Vault/Representation.lean) proves `Storable.exact_iff`. The [dynamic rules](../Noel/Vault/Storage.lean) use persistent conversions to install opaque boxed contracts alongside linear resources.
* [Invariant access](../Noel/Vault/Invariant.lean) retains the selected code, returns the public body and requires that same body back. [Indirection tests](../Tests/Indirection.lean) check saved-family rewriting and distinct codes with equal denotations.
* [The step operator](../Noel/Program/Step.lean) proves monotonicity and linear postcondition transport. [WP and TWP](../Noel/Program/WP.lean) directly evaluate its two fixed points. [Parameterized rules](../Noel/Program/Lifting.lean) derive substitution, value, frame and bind from the same [scalar rules](../Noel/Program/Rules.lean). [Dependency tests](../Tests/Boundary.lean) check the direction of reuse.
* [Run observations](../Noel/Program/Progress.lean) prove that scheduling labels preserve and cover pool steps. `Run.response` derives completion of a request on an infinite weakly fair run from explicit enabledness and rank conditions. Establishing those premises for a particular program and handling finite maximal runs require further work.
* [Scope regressions](../Tests/Notation.lean) exercise [local contracts](Carol.md) and reject foreign worlds, mismatched masks and attempts to prove termination from safety. [Atomic access tests](../Tests/Atomic.lean) exercise both closing styles, mask reduction and a total rule used in a safety proof. [Display tests](../Tests/Display.lean) check the actual Jingle output, including [the HeapLang clients](../Tests/ExperimentDisplay.lean). The [slot test](../Tests/Once.lean) checks the callback goal after agreement and rejects a missing input, a wrong address and a mismatched key.
* [Evaluation frames](../Noel/Program/Context.lean) compose and lift pure steps with proofs of both directions of the context law. [Search tests](../Tests/Focus.lean) check nesting, fallback, masks and rejection of positions inside a fork or a choice. Applying the resulting context to WP or TWP is checked through `wp_cut` and `twp_cut`.
* [Client proof](../Examples/Twice.lean) The clients `twice` and `twice_frame` apply the library rule and are clean. The independent [trace theorem](../Tests/Execution.lean) `twiceTrace` checks the two calls and their result for a concrete successor callback by computation.
* [Finite heaps](../Noel/Ghost/Heap.lean) support arbitrary location and value types, an exclusive authority and rational read shares. Splitting, joining, agreement, distinct addresses, fresh allocation, replacement and release hold under arbitrary compatible frames. [Tests](../Tests/Heap.lean) exhibit a frame that blocks a write through a half share and prove that an address can be reused after release.
* [HeapLang](HeapLang.md) instantiates the open logic with first-class closures, a finite heap and threads. All memory operations have total rules, including nondeterministic allocation. [Dynamic clients](../Examples/HeapLang/Cells.lean) prove strong termination for two independent cells and parallel readers under arbitrary scheduling. [Tests](../Tests/HeapLang/Semantics.lean) rule out dereferencing freed addresses and calling numbers.
* [Four linked HeapLang libraries](HeapLang.md#four-libraries-on-one-heap) share a code table and resource layout. The [combined safety theorem](../Examples/HeapLang/Linked.lean) covers the whole pool from any finite heap. The spin lock's exclusive ticket and the slot's two-outcome exclusion theorem are separate resource results.
* [Logical atomicity](LogicalAtomicity.md) has a native update, sequential and shared rules, a verified CAS retry loop and two [closed clients](../Examples/HeapLang/Atomic.lean). A separate ghost map tracks counter contributions. Stack clients reason about lists through the public contract.
* [Closure calls](../Examples/HeapLang/Calls.lean) link an identity implementation to the generic `twice` client from any finite heap. [Physical tests](../Tests/HeapLang/Semantics.lean) show that a missing code entry gets stuck. The [scheduler](../Tests/Execution.lean) records a checked pool step at each choice.
* [Concrete resources](../Noel/Vault/Resource.lean) prove the invariant table, mask, lookup, copying and fresh allocation laws for any interpreted code type. [Saved families](../Noel/Ghost/Agreement.lean) use the same [membership path](../Noel/Ghost/Signature.lean) as ordinary ownership.
* [Non-tail recursion](../Examples/HeapLang/Recursion.lean) proves `nonTailBody` without `sorryAx`. It builds the group premise for a concrete recursive function with a continuation. The physical lifting rules `step_pure` and `wp_pure_step`, same-mask absorption (`fupd_wp`, `fupd_twp`), atomic access (`wp_atomic`, `twp_atomic`), and the fork rules `wp_fork` and `twp_fork` are also checked.
* [Modularity](Modularity.md) links a recursive map client, a packed lock, a recursive reference and a concurrent counter. The [job slot](Once.md) closes a race with a recursive callback. Its safety theorem and logical exclusion theorem are separately audited. The operational [negative tests](../Tests/Modularity.lean) and [executable transitions](../Tests/Execution.lean) have no transitive proof holes. The recursive closure theorem and both safety and strong-termination adequacy are checked.
* [BI probes](../Tests/BI.lean) refute unrestricted Löb with identity delay for every `RA R` and test spatial reasoning without persistence. [Vault probes](../Tests/Vault.lean) check that arbitrary WP representation and a temporal instance are unavailable. [Import checks](../Tests/Boundary.lean) isolate semantic modules from tactics.

## Modular library checks

The [modular library interfaces](ModularLibraries.md) and their [linked regression tests](../Tests/Modularity/Integration.lean) run through `lake test`. They check [open and closed calls through a class field](../Tests/Modularity/Uniform.lean), the concurrent job slot, the directory client, [resource transport and recursive assumptions](FiberAndLibraries.md), a reordered signature, lock callbacks, the actual Canon compatibility argument and the failure of unrestricted unfolding. The [positivity test](../Tests/Positivity.lean) checks the expected kernel error in a temporary environment. Lean can insert a placeholder into a rejected named declaration. The [ambiguity test](../Tests/Modularity/Uniform.lean) uses an anonymous example to check the diagnostic without exporting a theorem.

The [update interface](../Noel/Vault/Update.lean) records the required provider laws. [Resource.lean](../Noel/Vault/Resource.lean) supplies the concrete operations and proofs of the validity, mask and store laws. No admitted term chooses a resource, update, formula interpreter or WP.

## What has no implementation yet

The [design and effort boundary](DesignAndEffort.md) classifies the open work. The [implementation order](Design.md#12-implementation-order) records the verified heap, its clients and possible future proof-mode extensions. There is no theorem lifting an arbitrary semantic predicate into storage. The design rules out that operation. Future work on storage consists of representations for specific data and proofs of their elimination lemmas.

## Separate HOL4 experiment

[The optional script](HOL.md#reproduce-the-probe) reconstructs a general equality rule and checks five finite examples. It is independent of the Lean build and axiom audit.

## Reproduce the audit

CI runs `lake build --wfail` and `lake test --wfail`, then replays the compiled declarations with Lean's `leanchecker`. The [community axiom auditor](https://github.com/leanprover-community/axiom-audit/tree/v0.1.2) checks transitive dependencies in the library, examples and tests. It allows `propext`, `Classical.choice` and `Quot.sound`. A dependency on `sorryAx` or a new axiom fails the check.

To reproduce the checks, run these commands at the project root. The last three use `axiom-audit` v0.1.2 built with the project's Lean toolchain and available on `PATH`. [CI](../.github/workflows/ci.yml) builds the tool separately, so consumers need no audit dependency.

```sh
lake build --wfail
lake test --wfail
lake env leanchecker Noel Examples Tests
lake env axiom-audit --root Noel --modules-from Noel
lake env axiom-audit --root Examples --modules-from Examples
lake env axiom-audit --root Tests --modules-from Tests
```

The directory scans include private declarations and modules that are absent from the main import. They follow dependencies into [Jingle](https://github.com/Wybxc/Jingle), which [checks its own modules](https://github.com/Wybxc/Jingle/blob/main/.github/workflows/lean.yml) separately. To inspect a theorem, open a Lean file in this project and ask Lean directly.

```lean
import Noel
import Examples.Twice

#print axioms Noel.Examples.twice
#print axioms Noel.adequacy
#print axioms Noel.total_adequacy
```
