# Proof status

This repository contains a buildable research skeleton. A successful build checks the terms supplied to Lean. Lean accepts a `sorry` by adding a dependency on `sorryAx`. **No end-to-end soundness result is claimed.** Neither this logic nor client proofs relying on admitted rules should be used to certify software.

## Reading a result

| Status | What Lean checked | Example |
|---|---|---|
| Clean | The declaration has no transitive dependency on `sorryAx`. Read the parameters to see the mathematical assumptions. | `wp_unfold` for an arbitrary BI and masked update |
| Clean with an explicit client premise | A conditional proof is complete. A caller must provide the premise. | `twiceUnder cut` |
| Direct gap | One or more proof bodies in the declaration are `sorry`. All fields that determine computation have definitions. | `lift_bind`, `Vault.masks` |
| Indirect gap | The proof body is present and uses incomplete rules or instances. | `twice`, `wp_group` |
| Planned | The artifact has no implementation yet. No successful build or axiom check exercises it. | General heap rules, logical atomicity and richer tactics |

There are 28 proof holes in 21 declarations. The 272 named audit checkpoints comprise 174 clean declarations and 98 with a direct or indirect dependency on `sorryAx`. Checkpoints are a selection of public definitions, theorems and tests. They are **not** a percentage of the work completed.

## What already has proofs

* [Resource semantics](../Noel/Core/Resource.lean) defines a unital discrete RA interface, extension, the valid carrier and increasing assertions. Reflexivity and transitivity of extension and preservation of increasingness are proved. The fields of `RA` are specifications for each algebra.
* [Native BI](../Noel/Core/BI.lean) proves the resource interpretation of the complete order, both residuals, the separating monoid, persistence, weakening and basic updates. B1–B8 are retired. [Carol](../Noel/Carol/Bridge.lean) derives the additional interface laws for the proof mode.
* [Fibered predicates](../Noel/Core/Fiber.lean) prove pointwise BI, classification, substitution, three adjunctions and their base-change laws. The frame-preserving core has checked strength, refinement, universality and idempotence proofs. The ordinary frame and wand rules, their TWP counterparts, and removal of the frame quantifier for each WP are checked. Contextual framing permits a frame that depends on the current parameter. [The wipe test](../Tests/Fiber.lean) proves that framing strictly changes a transformer that erases an owned resource. R1 is retired.
* [Indexed updates](../Noel/Core/Update.lean) establish substitution, composition, framing and basic-to-world lifting. [The store](../Noel/Vault/Update.lean) proves the two mask-specific laws, giving a checked `Store.updates` for any supplied store. U1–U5 are retired. The concrete provider and its invariant operations still have separate obligations.
* [Fixed points](../Noel/Core/FixedPoint.lean) defines both extrema in entailment order. It proves induction, coinduction, unfolding for both fixed points and the comparison of the least and greatest solutions. These results require only a complete order.
* [Storage](../Noel/Vault/Representation.lean) defines the code datatype, denotation, composition of representation witnesses and world satisfaction. For example `repEx` proves preservation of a natural-number existential. `Tests.storedContract` checks inference for a composite stored assertion, with no manually chosen code. [The saved-predicate probe](../Tests/Indirection.lean) also checks implicit selection of represented predicates, preservation of that choice by substitution, and rejection of an arbitrary WP by instance search. A dictionary supplies the tokens. Constructing and validating those tokens is separate work.
* [Representation transport](../Noel/Vault/Representation.lean) retains the original code under equality of assertions. `inv_transport` and the [saved-family regression](../Tests/Indirection.lean) reduce to reflexivity. None of these results depends on the pending storage provider.
* [The step equation](../Noel/Program/Step.lean) proves monotonicity and recovers the previous small-step clause by reduction. [The lifting](../Noel/Core/Lifting.lean) proves substitution and linear postcondition transport for both extrema. [WP](../Noel/Program/WP.lean) derives the closed equations `wp_eq` and `twp_eq`, the indexed value law `lift_value`, `wp_unfold` and `wp_value`. [The return rule](../Noel/Program/Rules.lean) and its [proof-mode test](../Tests/Carol.lean) are clean. These statements use arbitrary `Noel.BI` and `MaskedUpdate` instances. Contextual substitution, `twp_unfold`, `twp_value`, `twp_implies_wp`, `twp_pure_step` and `Cell.identityTotal` are clean. The physical termination theorem is stated with gap A2.
* [Run observations](../Noel/Program/Progress.lean) prove that scheduling labels preserve and cover pool steps. `Run.response` derives completion of a request on an infinite weakly fair run from explicit enabledness and rank conditions. Establishing those premises for a particular program and handling finite maximal runs require further work.
* [Local contracts](Carol.md) reduce to the existing semantics. [Scope regressions](../Tests/Local.lean) check these equalities and reject changes of mode or mask. [Display tests](../Tests/Display.lean) check the actual IPM output, including [all four experiments](../Tests/ExperimentDisplay.lean). The tests check interface behavior even when a proof term depends on a pending rule.
* [Evaluation frames](../Noel/Program/Context.lean) compose and lift pure steps with proofs of both directions of the context law. [Search tests](../Tests/Focus.lean) check nesting, fallback, masks and rejection of positions inside a fork or a choice. Applying the resulting context to WP or TWP uses R2.
* [Client proof](../Examples/Twice.lean) `twiceUnder` has the sequencing rule as a visible parameter. No constant is declared to inhabit that parameter. The ordinary clients `twice` and `twice_frame` apply the library rule and have the dependencies listed below. The independent [trace theorem](../Tests/Execution.lean) `twiceTrace` checks the two calls and their result for a concrete successor callback by computation.
* [One-cell language](../Examples/Cell.lean) supplies concrete evaluation-context, sequencing and entry proofs. The theorem `unresolved` proves that a missing implementation is stuck. The identity provider is checked. The client and composition rely on the unfinished program rules.
* [Concrete resources](../Noel/Vault/Resource.lean) include the full representation of the table, masks and saved families. C1 is checked: restricting a valid product resource preserves every validity clause, including finite support, single-valuedness, counts, and authority agreement. `start_valid` checks validity of the initial resource without relying on the pending RA instance. The one-cell [memory algebra](../Examples/Closed.lean) implements every RA law. The proof that the resource splits into the initial assertions still needs C11.
* [Non-tail recursion](../Examples/Recursion.lean) proves `nonTailBody` without `sorryAx`. It builds the group premise for a concrete recursive function with a continuation. The physical lifting rules `step_pure` and `wp_pure_step` are also checked. The original gap label R3 is retired.
* [Modularity](Modularity.md) links a recursive map client, a packed lock, a recursive reference and a concurrent counter. Public client terms are present. The operational [negative tests](../Tests/Modularity.lean) and [executable transitions](../Tests/Execution.lean) have no transitive proof holes. Each linked WP example uses at least one pending rule.
* [Adapter probe](../Tests/BI.lean) refutes `BILoeb (Assertion R)` for every `RA R`. [Boundary tests](../Tests/Vault.lean) exercise representation synthesis and check that automatic instances for arbitrary WP, Löb and later contractiveness are absent. Failure of instance search only tests the current instance environment.

## Direct gaps

IDs appear beside their proof terms. Names below omit the `Noel.` prefix. Replace a proof body in place and delete the matching row when it is complete.

| ID | Declaration | Obligation |
|---|---|---|
| C2 | `Vault.masks` | Identify ownership of the zero indicator with the unit. |
| C3 | `Vault.masks` | Split and combine mask indicators, using the pointwise bound of one. |
| C4 | `Vault.store_valid` | Duplicate invariant handle graphs via the core. |
| C5 | `Vault.store_valid` | Duplicate saved-family graphs via the core. |
| C6 | `Vault.store_valid` | Use single-valuedness of the saved graph. |
| C7 | `Vault.store_valid` | Allocate a saved name outside the frame's finite support. |
| C8 | `Vault.store_valid` | Use authority inclusion to establish lookup. |
| C9 | `Vault.store_valid` | Exclude two disabled counts at the same name. |
| C10 | `Vault.store_valid` | Extend inside the namespace off the finite table and disabled supports. |
| C11 | `Vault.start_pool` | Split the initial resource into the empty world, full mask and user resource. |
| I1 | `Vault.Store.access` | Use lookup, a unique row and mask splitting to return the body and its close wand. |
| I2 | `Vault.Store.alloc` | Extend the authoritative table, package a closed row and return a handle. |
| S1 | `Vault.packBox` | Derive the two boxed conversions for a persistent assumption and truth. |
| S2 | `Vault.packSep` | Reassociate the conversions for two payloads, once in each direction. |
| S3 | `Vault.Store.token_persistent` | Use handle_copy under the existential name and the namespace fact. |
| R6 | `wp_access` | Consume the closing wand at the same physical atomic step and restore the original mask. |
| M1 | `Shared.primitive` | Agree on the physical state and update the authority and fragment together. |
| L1 | `Shared.SpinLock.takeStep` | Perform CAS and decode the payload on success. Restore the occupied branch on failure. |
| L2 | `Shared.SpinLock.putStep` | Exclude a second ticket and re-encode the payload on release. |
| M2 | `Shared.splitOwn` | Split ownership at the user component of the concrete product resource. |
| R7 | `wp_fork` | Restore the parent state and transfer the child WP into the singleton child list. |
| K1 | `Shared.Counter.mark` | Use worker agreement to update the zero bit and its fragment to one. Preserve the other worker and prove the sum bound. |
| R2 | `lift_bind` | Prove operational sequencing for both extrema at varying parameters. Lift and reflect every active-context step, preserving all children. |
| R4 | `fupd_wp` | Absorb a same-mask update into a WP. |
| R5 | `wp_atomic` | Change masks around a non-value whose every successor is a value. |
| G1 | `Canon.sound` | Prove the least closure productive, then use external coinduction. |
| A1 | `adequacy` | Maintain thread and state resources along arbitrary finite executions. |
| A2 | `total_adequacy` | Prove accessibility of the pool from the least fixed point. The safety field also uses A1. |

The [update interface](../Noel/Vault/Update.lean) records the required provider laws. [Resource.lean](../Noel/Vault/Resource.lean) supplies the operations, a proof of initial validity and pending proof terms for the remaining laws. None of the admitted terms chooses a resource, update, formula interpreter or WP.

## Indirect dependencies

| Kind | Declaration | Why the checkpoint is pending |
|---|---|---|
| via | `Canon.recursive` | Uses G1 after a certified entry step |
| via | `Canon.Stage.seqCut` | The closed case uses R2 |
| via | `Traversal.traverse_spec` | Uses staged sequencing and hence R2 |
| via | `Traversal.ordinary` | Instantiates the provider at the closed stage |
| via | `Traversal.copy` | Uses G1 and a supplied uniform map theorem |
| via | `Traversal.linked` | Combines G1 with the provider using R2 |
| via | `Vault.Store.install` | I2 and S3. |
| via | `Vault.Store.atomic` | I1 and R6. |
| via | `Tests.Storage.callback` | The packing instances use S1 and S2. |
| via | `Shared.read` | M1 with a concrete physical step. |
| via | `Shared.write` | M1 with a concrete physical step. |
| via | `Shared.cas` | M1 with a concrete physical step. |
| via | `Shared.openAtomic` | Concrete store validity and the atomic access rule. |
| via | `Shared.SpinLock.make` | Installation with the initializer’s chosen code. |
| via | `Shared.SpinLock.tryAcquire` | Atomic access, CAS and L1. |
| via | `Shared.SpinLock.spinBody` | Staged sequencing and tryAcquire. |
| via | `Shared.SpinLock.acquire` | The retry body and G1. |
| via | `Shared.SpinLock.release` | Atomic access, store and L2. |
| via | `Shared.LockClient.roundTrip` | Both public lock operations and sequencing. |
| via | `Shared.LockClient.register` | Storage composition, boxed callback and lock creation. |
| via | `Shared.LockClient.invoke` | Acquire, apply a stored callback and release. |
| via | `Shared.safe` | The initial pool C11, resource split M2 and safety adequacy A1. |
| via | `Shared.Landin.applyLoaded` | Client sequencing uses R2 and the concrete model. |
| via | `Shared.Landin.representable` | The descriptor contains a handle in the concrete model. |
| via | `Shared.Landin.install` | Install the actual stored code. |
| via | `Shared.Landin.readCell` | Apply the physical load rule and reassemble the existential. |
| via | `Shared.Landin.fetch` | Open the invariant for one load. |
| via | `Shared.Landin.checkBody` | Combine the ordinary read with a staged callback. |
| via | `Shared.Landin.call` | Guarded export G1 with a checked body. |
| via | `Shared.Landin.realize` | Apply the closed call theorem to the descriptor. |
| via | `Shared.Landin.loadCallback` | Return the realized callback after the invariant has closed. |
| via | `Shared.Landin.run` | Write, install and invoke the separate dispatch client. |
| via | `Shared.Landin.closed` | Use the concrete starting resource and A1. |
| via | `Shared.Landin.linked` | Supply the concrete code table. |
| via | `Vault.Store.share` | I2 and S3 at one fixed representation. |
| via | `Vault.Store.atomicInv` | I1 and R6 for a represented assertion. |
| via | `Shared.spawn` | Specialize R7 to the concrete child and parent result. |
| via | `Shared.Counter.checkBody` | Use staged sequencing with the two protocol operations. |
| via | `Shared.Counter.increment` | Check the loop entry and export its recursive specification. |
| via | `Shared.Counter.make` | Store the initial bits and word in one invariant. |
| via | `Shared.Counter.readRow` | Reassemble the row after a physical load. |
| via | `Shared.Counter.snapshot` | Atomic read and frame the unspent ticket. |
| via | `Shared.Counter.casRow` | M1 and K1, update absorption and the two CAS outcomes. |
| via | `Shared.Counter.attempt` | Atomic access and the success and retry postconditions. |
| via | `Shared.Counter.worker` | Instantiate the protocol at each worker. |
| via | `Shared.Counter.child` | Discharge the child WP with its own ticket. |
| via | `Shared.Counter.parallel` | Transfer the child ticket and run the main worker. |
| via | `Shared.Counter.splitInitial` | M2 at the concrete initial resource. |
| via | `Shared.Counter.run` | Initialize, allocate and execute both workers. |
| via | `Shared.Counter.linked` | Concrete code, resource split and A1. |
| via | `Shared.LinkedLock.child` | Fork the first protected invocation using R7. |
| via | `Shared.LinkedLock.parallel` | Use one shared handle in both threads. |
| via | `Shared.LinkedLock.run` | Pack the callback specification and allocate before forking. |
| via | `Shared.LinkedLock.callback` | Apply the closed non-tail recursive theorem. |
| via | `Shared.LinkedLock.linked` | Compose the callback, the lock client, the two workers and A1. |
| via | `Shared.LockClient.registerAt` | Pack a callback while keeping its exact proof stage. |
| via | `Shared.LockClient.invokeAt` | Close the critical section with the same stage as the stored specification. |
| via | `twp_cut` | R2 specialized to total correctness |
| via | `twp_seq_cut` | R2 and the checked total pure-step rule |
| via | `wp_focus` | Uses R2 through `wp_cut` for the selected context. |
| via | `twp_focus` | Uses R2 through `twp_cut` for the selected context. |
| via | `Canon.Stage.cut` | Its closed case uses `wp_cut`. |
| via | `Canon.Stage.focus` | Uses `Stage.cut` and the checked pure-step rule. |
| via | `Canon.Stage.wand` | Specializes `Stage.cut` to the identity context. |
| via | `wp_bind` | Unit specialization of R2 at the greatest fixed point |
| via | `twp_bind` | Unit specialization of R2 at the least fixed point |
| via | `wp_cut` | R2 |
| via | `wp_seq_cut` | R2, with the checked pure-step rule |
| via | `Examples.twice` | Uses `Canon.Stage.focus` through `wp_apply` |
| via | `Examples.twice_frame` | Uses `Canon.Stage.focus` and `Canon.Stage.wand` |
| via | `Examples.fromStoredData` | Uses `Canon.Stage.focus` and requires a separate `realize` premise |
| via | `Cell.client` | Applies `wp_focus` to a real evaluation context |
| via | `Cell.linked` | Composes the client and identity provider |
| via | `Cell.nonTail` | Applies G1 through `wp_group` to the checked body |
| via | `Cell.totalIdentity` | Uses C11 and total adequacy on the checked total identity provider |
| via | `Cell.closed` | Specializes the model, uses C11, the linked client and A1 |
| via | `Canon.wp_group` | Applies G1 to a group of named entries |

These rows describe the selected checkpoints. When a direct proof is filled in and the declaration still depends on other holes, keep a `via` row for it.

## What has no implementation yet

The [design and effort boundary](DesignAndEffort.md) classifies the open work. The [implementation order](Design.md#12-implementation-order) covers general finite-heap support, heap and fork lifting rules, client benchmarks and possible future proof-mode extensions. There is no theorem lifting an arbitrary semantic predicate into storage. The design rules out that operation. Future work on storage consists of representations for specific data and proofs of their elimination lemmas.

## Separate HOL4 experiment

[The optional script](HOL.md#reproduce-the-probe) reconstructs a general equality rule and checks five finite examples. It supplies no Lean proof or axiom and does not enter the counts above.

## Reproduce the audit

```sh
lake build
python3 scripts/check.py
lake env lean scripts/Audit.lean
python3 scripts/check.py --strict
```

The ordinary check matches every marked hole against this ledger and compares named checkpoints against Lean's transitive axiom analysis. The last command is a release gate. It **currently exits with failure** by design. Run `lake build` after editing sources so the audit sees current module files.

The source check also compiles the README example, the complete examples in the [Carol guide](Carol.md) and the standalone client in the [design](Design.md). For the README it checks `Preserves` by definitional equality and specializes `twice_frame` to an explicit sequencing operation, full mask and framed result. [Audit.lean](../scripts/Audit.lean) uses `Lean.collectAxioms` on declarations in the project namespaces. It permits the usual `propext`, `Quot.sound` and `Classical.choice`, along with `sorryAx` for development. The [source check](../scripts/check.py) rejects unmarked holes and explicit axiom declarations. This is a regression aid. It cannot establish consistency of class assumptions, adequacy of an operational model, or the impossibility of metaprogramming tricks. To inspect a theorem interactively, import its module and run `#print axioms Noel.Examples.twice` or `#print axioms Noel.wp_unfold`.
