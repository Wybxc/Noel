# Proof status

This repository contains a buildable research mechanization. A successful build checks the terms supplied to Lean. Lean accepts a `sorry` by adding a dependency on `sorryAx`; this snapshot has no tracked `sorry` terms and no audited dependency on `sorryAx`. The checked statements remain subject to their stated parameters and assumptions, and the project does not claim a final verdict on future research directions.

## Reading a result

| Status | What Lean checked | Example |
|---|---|---|
| Clean | The declaration has no transitive dependency on `sorryAx`. Read the parameters to see the mathematical assumptions. | `wp_unfold` for an arbitrary BI and masked update |
| Clean with an explicit client premise | A conditional proof is complete. A caller must provide the premise. | `fromStoredData` with its realization premise |
| Direct gap | One or more proof bodies in the declaration are `sorry`. All fields that determine computation have definitions. | None in this snapshot |
| Indirect gap | The proof body is present and uses incomplete rules or instances. | None in this snapshot |
| Planned | The artifact has no implementation yet. No successful build or axiom check exercises it. | General heap rules, logical atomicity and richer tactics |

There are 0 proof holes in 0 declarations. The 358 named audit checkpoints comprise 358 clean declarations and 0 with a direct or indirect dependency on `sorryAx`. Checkpoints are a selection of public definitions, theorems and tests. They are **not** a percentage of the work completed.

## What already has proofs

* [Resource semantics](../Noel/Core/Resource.lean) defines a unital discrete RA interface, extension, the valid carrier and increasing assertions. Reflexivity and transitivity of extension and preservation of increasingness are proved. The fields of `RA` are specifications for each algebra.
* [Native BI](../Noel/Core/BI.lean) proves the resource interpretation of the complete order, both residuals, the separating monoid, persistence, weakening and basic updates. B1–B8 are retired. [Carol](../Noel/Carol/Bridge.lean) derives the additional interface laws for the proof mode.
* [Fibered predicates](../Noel/Core/Fiber.lean) prove pointwise BI, classification, substitution, three adjunctions and their base-change laws. The frame-preserving core has checked strength, refinement, universality and idempotence proofs. The ordinary frame and wand rules, their TWP counterparts, and removal of the frame quantifier for each WP are checked. Contextual framing permits a frame that depends on the current parameter. [The wipe test](../Tests/Fiber.lean) proves that framing strictly changes a transformer that erases an owned resource. R1 is retired.
* [Indexed updates](../Noel/Core/Update.lean) establish substitution, composition, framing and basic-to-world lifting. [The store](../Noel/Vault/Update.lean) proves the two mask-specific laws, giving a checked `Store.updates` for any supplied store. `Store.access` opens a represented row for one step with a linear close wand using lookup, the mask split, and the two exclusivity laws; `Store.alloc` chooses a fresh name against the finite supports of the frame, extends the authoritative table, and installs the closed row. `wp_access` consumes the closing wand in the same physical atomic step. U1–U5 are retired.
* [Fixed points](../Noel/Core/FixedPoint.lean) defines both extrema in entailment order. It proves induction, coinduction, unfolding for both fixed points and the comparison of the least and greatest solutions. These results require only a complete order.
* [Storage](../Noel/Vault/Representation.lean) defines the code datatype, denotation, composition of representation witnesses and world satisfaction. For example `repEx` proves preservation of a natural-number existential. `Tests.storedContract` checks inference for a composite stored assertion, with no manually chosen code. [The saved-predicate probe](../Tests/Indirection.lean) also checks implicit selection of represented predicates, preservation of that choice by substitution, and rejection of an arbitrary WP by instance search. `packBox` and `packSep` prove that a boxed fact can be stored using only truth and that two chosen codes combine in both directions. `token_persistent` proves that a concrete handle token keeps its existential name and namespace fact. A dictionary supplies the tokens. Constructing and validating those tokens is separate work.
* [Representation transport](../Noel/Vault/Representation.lean) retains the original code under equality of assertions. `inv_transport` and the [saved-family regression](../Tests/Indirection.lean) reduce to reflexivity. None of these results depends on an admitted storage provider.
* [The step equation](../Noel/Program/Step.lean) proves monotonicity and recovers the previous small-step clause by reduction. [The lifting](../Noel/Core/Lifting.lean) proves substitution and linear postcondition transport for both extrema. [WP](../Noel/Program/WP.lean) derives the closed equations `wp_eq` and `twp_eq`, the indexed value law `lift_value`, `wp_unfold` and `wp_value`. [The return rule](../Noel/Program/Rules.lean) and its [proof-mode test](../Tests/Carol.lean) are clean. These statements use arbitrary `Noel.BI` and `MaskedUpdate` instances. Contextual substitution, `twp_unfold`, `twp_value`, `twp_implies_wp`, `twp_pure_step` and `Cell.identityTotal` are clean. Both bind rules `wp_bind` and `twp_bind` are checked by coinduction and induction respectively, with the certified context laws lifting and reflecting every active-context step while preserving children. The physical termination theorem `total_adequacy` is checked: least-fixed-point induction over pooled derivations yields accessibility for every schedule.
* [Run observations](../Noel/Program/Progress.lean) prove that scheduling labels preserve and cover pool steps. `Run.response` derives completion of a request on an infinite weakly fair run from explicit enabledness and rank conditions. Establishing those premises for a particular program and handling finite maximal runs require further work.
* [Scope regressions](../Tests/Notation.lean) exercise [local contracts](Carol.md) and reject changes of world, mode or mask. [Display tests](../Tests/Display.lean) check the actual IPM output, including [all four experiments](../Tests/ExperimentDisplay.lean). The [slot test](../Tests/Once.lean) checks the callback goal after agreement and rejects a missing input, a wrong address and a mismatched key.
* [Evaluation frames](../Noel/Program/Context.lean) compose and lift pure steps with proofs of both directions of the context law. [Search tests](../Tests/Focus.lean) check nesting, fallback, masks and rejection of positions inside a fork or a choice. Applying the resulting context to WP or TWP is checked through `wp_cut` and `twp_cut`.
* [Client proof](../Examples/Twice.lean) The clients `twice` and `twice_frame` apply the library rule and are clean. The independent [trace theorem](../Tests/Execution.lean) `twiceTrace` checks the two calls and their result for a concrete successor callback by computation.
* [One-cell language](../Examples/Cell.lean) supplies concrete evaluation-context, sequencing and entry proofs. The theorem `unresolved` proves that a missing implementation is stuck. The identity provider is checked, and so are the ordinary client and its composition with that provider. The exported recursion and total execution are checked.
* [Concrete resources](../Noel/Vault/Resource.lean) include the full representation of the table, masks and saved families. C1 is checked: restricting a valid product resource preserves every validity clause, including finite support, single-valuedness, counts, and authority agreement. C2 and C3 are checked: the mask indicators satisfy their identity and additive splitting laws, including disjointness forced by validity. `store_valid` checks persistent handles and saved families, saved-family agreement, fresh saved allocation, authority lookup, single-use disabled names, and extension inside a namespace off the finite table and disabled supports. `start_valid` checks validity of the initial resource without relying on the composed instance for `Res U`, and `start_pool` splits it into the empty world, full mask and initial user component. `Shared.splitOwn` splits a valid composed user resource into its two ownership pieces without weakening the concrete product algebra. The one-cell [memory algebra](../Examples/Closed.lean) implements every RA law.
* [Non-tail recursion](../Examples/Recursion.lean) proves `nonTailBody` without `sorryAx`. It builds the group premise for a concrete recursive function with a continuation. The physical lifting rules `step_pure` and `wp_pure_step`, same-mask absorption (`fupd_wp`), the atomic access rule `wp_atomic`, and the fork rule `wp_fork` are also checked. The original gap label R3 is retired.
* [Modularity](Modularity.md) links a recursive map client, a packed lock, a recursive reference and a concurrent counter. The [job slot](Once.md) closes a race with a recursive callback. Its safety theorem and logical exclusion theorem are separately audited. The operational [negative tests](../Tests/Modularity.lean) and [executable transitions](../Tests/Execution.lean) have no transitive proof holes. The recursive closure theorem and both safety and strong-termination adequacy are checked.
* [Adapter probe](../Tests/BI.lean) refutes `BILoeb (Assertion R)` for every `RA R`. [Boundary tests](../Tests/Vault.lean) exercise representation synthesis and check that automatic instances for arbitrary WP, Löb and later contractiveness are absent. Failure of instance search only tests the current instance environment.

## Modular library checks

The [modular library interfaces](ModularLibraries.md) and their [linked regression tests](../Tests/Modularity/Integration.lean) run in the default build. They check the concurrent job slot, the directory client, [resource and stage transport](FiberAndLibraries.md), a reordered signature, lock callbacks, the actual Canon compatibility argument and the failure of unrestricted unfolding. The [positivity rejection](../scripts/Positivity.lean) runs separately so error recovery cannot introduce a declaration into the library.

## Direct gaps

No direct gaps remain in this snapshot. If a proof body is replaced by `sorry`, mark it with its gap ID and add the corresponding row here.

| ID | Declaration | Obligation |
|---|---|---|

The [update interface](../Noel/Vault/Update.lean) records the required provider laws. [Resource.lean](../Noel/Vault/Resource.lean) supplies the concrete operations and proofs of the validity, mask and store laws. No admitted term chooses a resource, update, formula interpreter or WP.

## Indirect dependencies

| Kind | Declaration | Why the checkpoint is pending |
|---|---|---|

No selected checkpoint depends transitively on a hole in this snapshot. If a direct hole is reintroduced, keep a `via` row for every checkpoint that still depends on it.

## What has no implementation yet

The [design and effort boundary](DesignAndEffort.md) classifies the open work. The [implementation order](Design.md#12-implementation-order) covers general finite-heap support, heap lifting rules and forked heap programs, client benchmarks and possible future proof-mode extensions. There is no theorem lifting an arbitrary semantic predicate into storage. The design rules out that operation. Future work on storage consists of representations for specific data and proofs of their elimination lemmas.

## Separate HOL4 experiment

[The optional script](HOL.md#reproduce-the-probe) reconstructs a general equality rule and checks five finite examples. It supplies no Lean proof or axiom and does not enter the counts above.

## Reproduce the audit

```sh
lake build
lake env lean -DwarningAsError=true scripts/Positivity.lean
python3 scripts/check.py
lake env lean scripts/Audit.lean
python3 scripts/check.py --strict
```

The ordinary check matches every marked hole against this ledger and compares named checkpoints against Lean's transitive axiom analysis. The last command is the release gate and passes with zero holes. Run `lake build` after editing sources so the audit sees current module files.

The source check also compiles the README example, the complete examples in the [Carol guide](Carol.md) and the standalone client in the [design](Design.md). Quoted Lean fragments in the [four experiments](Modularity.md), [modular libraries](ModularLibraries.md) and [job slot](Once.md) are checked against the compiled examples. Quoted Carol goals are checked against the printer snapshots. [Audit.lean](../scripts/Audit.lean) uses `Lean.collectAxioms` on declarations in the project namespaces. It permits the usual `propext`, `Quot.sound` and `Classical.choice`; any dependency on `sorryAx` marks a checkpoint pending and fails the strict gate. The [source check](../scripts/check.py) rejects unmarked holes and explicit axiom declarations. This is a regression aid. It cannot establish consistency of class assumptions, adequacy of an operational model, or the impossibility of metaprogramming tricks. To inspect a theorem interactively, import its module and run `#print axioms Noel.Examples.twice` or `#print axioms Noel.wp_unfold`.
