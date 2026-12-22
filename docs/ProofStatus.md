# Proof status

This repository contains a buildable research skeleton. A successful build checks the terms supplied to Lean. Lean accepts a `sorry` by adding a dependency on `sorryAx`. **No end-to-end soundness result is claimed.** Neither this logic nor client proofs relying on admitted rules should be used to certify software.

## Reading a result

| Status | What Lean checked | Example |
|---|---|---|
| Clean | The declaration has no transitive dependency on `sorryAx`. Read the parameters to see the mathematical assumptions. | `wp_unfold` for an arbitrary BI and masked update |
| Clean with an explicit client premise | A conditional proof is complete. A caller must provide the premise. | `twiceUnder cut` |
| Direct gap | One or more proof bodies in the declaration are `sorry`. All fields that determine computation have definitions. | `wp_bind`, `Assertion.bi` |
| Indirect gap | The proof body is present and uses incomplete rules or instances. | `twice`, `wp_group` |
| Planned | The artifact has no implementation yet. No successful build or axiom check exercises it. | General heap rules, concurrency benchmarks and richer tactics |

There are 32 proof holes in 15 declarations. The 58 named audit checkpoints comprise 32 clean declarations and 26 with a direct or indirect dependency on `sorryAx`. Checkpoints are a selection of public definitions, theorems and tests. They are **not** a percentage of the work completed.

## What already has proofs

* [Resource semantics](../LaterFree/Core/Resource.lean) defines a unital discrete RA interface, extension, the valid carrier and increasing assertions. Reflexivity and transitivity of extension and preservation of increasingness are proved. The fields of `RA` are specifications for each algebra.
* [BI operations](../LaterFree/Core/Adapter.lean) include pointwise connectives, quantifiers, core persistence and an identity interpretation of the compatibility operation. `Assertion.base` and `Assertion.ext` are clean. The record `Assertion.bi` includes admitted fields. A theorem specialized to this record may inherit those dependencies even if it uses one of its finished fields.
* [Fixed points](../LaterFree/Core/FixedPoint.lean) defines both extrema in entailment order. It proves induction, coinduction, both inequalities for the greatest fixed point and their equivalence. These results quantify over an arbitrary `BI`.
* [Storage](../LaterFree/Core/Storage.lean) defines the code datatype, denotation, composition of representation witnesses and world satisfaction. For example `repEx` proves preservation of a natural-number existential. A dictionary supplies the tokens. Constructing and validating those tokens is separate work.
* [WP](../LaterFree/Program/WP.lean) proves monotonicity for the thread list and the full transformer, then derives `wp_unfold` and `wp_value`. [The return rule](../LaterFree/Program/Rules.lean) and its [proof-mode test](../Tests/ProofMode.lean) are clean. These statements use arbitrary `BI` and `BIFUpdate` instances.
* [Client proof](../Examples/Twice.lean) `twiceUnder` has the sequencing rule as a visible parameter. No constant is declared to inhabit that parameter. The ordinary client `twice` applies the actual library rule and has the dependencies listed below.
* [One-cell language](../Examples/Cell.lean) supplies concrete evaluation-context, sequencing and entry proofs. The theorem `unresolved` proves that a missing implementation is stuck. The identity provider is checked. The client and composition rely on the unfinished program rules.
* [Concrete resources](../LaterFree/Core/Concrete.lean) include the full representation of the table, masks and saved families. `start_valid` checks validity of the initial resource without relying on the pending RA instance. The one-cell [memory algebra](../Examples/Closed.lean) implements every RA law. The proof that the resource splits into the initial assertions still needs C11.
* [Non-tail recursion](../Examples/Recursion.lean) proves `nonTailBody` without `sorryAx`. It builds the group premise for a concrete recursive function with a continuation. The physical lifting rules `step_pure` and `wp_pure_step` are also checked. The original gap label R3 is retired.
* [Adapter probe](../Tests/Bridge.lean) constructs a small independent BI and refutes `BILoeb One`. [Boundary tests](../Tests/Storage.lean) exercise representation synthesis and check that automatic instances for arbitrary WP, Löb and later contractiveness are absent. Failure of instance search only tests the current instance environment.

## Direct gaps

IDs appear beside their proof terms. Names below omit the `LaterFree.` prefix. Replace a proof body in place and delete the matching row when it is complete.

| ID | Declaration | Obligation |
|---|---|---|
| B1 | `Assertion.bi` | Prove both unit laws packaged by `emp_sep`. |
| B2 | `Assertion.bi` | Reassociate a split into valid subresources. |
| B3 | `Assertion.bi` | Introduce a wand from an entailment with a separated input. |
| B4 | `Assertion.bi` | Apply a wand to its separately owned argument. |
| B5 | `Assertion.bi` | Use core idempotence for persistence. |
| B6 | `Assertion.bi` | Project a persistent left operand through a split. |
| B7 | `Assertion.basic` | Compose two updates against the same arbitrary frame. |
| B8 | `Assertion.basic` | Include the preserved resource in the frame passed to the update. |
| C1 | `Concrete.resource` | Show that restricting a valid product to a subresource preserves all validity clauses. |
| C2 | `Concrete.masks` | Identify ownership of the zero indicator with the unit. |
| C3 | `Concrete.masks` | Split and combine mask indicators, using the pointwise bound of one. |
| C4 | `Concrete.store_valid` | Duplicate invariant handle graphs via the core. |
| C5 | `Concrete.store_valid` | Duplicate saved-family graphs via the core. |
| C6 | `Concrete.store_valid` | Use single-valuedness of the saved graph. |
| C7 | `Concrete.store_valid` | Allocate a saved name outside the frame's finite support. |
| C8 | `Concrete.store_valid` | Use authority inclusion to establish lookup. |
| C9 | `Concrete.store_valid` | Exclude two disabled counts at the same name. |
| C10 | `Concrete.store_valid` | Extend inside the namespace off the finite table and disabled supports. |
| C11 | `Concrete.start_pool` | Split the initial resource into the empty world, full mask and user resource. |
| U1 | `Store.updates` | Set aside the mask difference and return its restoration update. |
| U2 | `Store.updates` | Map an entailment under the world update. |
| U3 | `Store.updates` | Thread world satisfaction through consecutive mask changes. |
| U4 | `Store.updates` | Establish strong mask framing using exclusivity of enabled names. |
| U5 | `Store.updates` | Frame a disjoint resource through a world update. |
| I1 | `Store.access` | Use lookup, a unique row and mask splitting to return the body and its close wand. |
| I2 | `Store.alloc` | Extend the authoritative table, package a closed row and return a handle. |
| R1 | `wp_wand` | Transfer a linear postcondition transformer through the main thread. |
| R2 | `wp_bind` | Lift and reflect all active-context steps, preserving all children. |
| R4 | `fupd_wp` | Absorb a same-mask update into a WP. |
| R5 | `wp_atomic` | Change masks around a non-value whose every successor is a value. |
| G1 | `Group.sound` | Prove the least closure productive, then use external coinduction. |
| A1 | `adequacy` | Maintain thread and state resources along arbitrary finite executions. |

The [update interface](../LaterFree/Core/Update.lean) records the required provider laws. [Concrete.lean](../LaterFree/Core/Concrete.lean) supplies the operations, a proof of initial validity and pending proof terms for the remaining laws. None of the admitted terms chooses a resource, update, formula interpreter or WP.

## Indirect dependencies

| Kind | Declaration | Why the checkpoint is pending |
|---|---|---|
| via | `wp_frame` | R1 |
| via | `wp_cut` | R1 and R2 |
| via | `wp_seq_cut` | R1 and R2, with the checked pure-step rule |
| via | `Examples.twice` | Uses `wp_seq_cut` through `wp_apply` |
| via | `Examples.twice_frame` | Uses `wp_seq_cut` and `wp_wand` |
| via | `Examples.fromStoredData` | Uses `wp_seq_cut` and requires a separate `realize` premise |
| via | `Cell.client` | Applies `wp_seq_cut` to a real evaluation context |
| via | `Cell.linked` | Composes the client and identity provider |
| via | `Cell.nonTail` | Applies G1 through `wp_group` to the checked body |
| via | `Cell.closed` | Specializes the model, uses C11, the linked client and A1 |
| via | `wp_group` | Applies G1 to a group of named entries |

These rows describe the selected checkpoints. Other declarations such as local instances built with `Assertion.bi` can also inherit gaps. `Initial` uses `Store.updates`. Finishing A1 alone therefore leaves a dependency on the adapter until the upstream records are complete. If a direct proof is filled in and the declaration still depends on other holes, keep a `via` row for it.

## What has no implementation yet

The [design and effort boundary](DesignAndEffort.md) classifies the open work. The [implementation order](Design.md#12-implementation-order) covers general finite-heap support, heap and fork lifting rules, client benchmarks and possible future proof-mode extensions. There is no theorem lifting an arbitrary semantic predicate into storage. The design rules out that operation. Future work on storage consists of representations for specific data and proofs of their elimination lemmas.

## Reproduce the audit

```sh
lake build
python3 scripts/check.py
lake env lean scripts/Audit.lean
python3 scripts/check.py --strict
```

The ordinary check matches every marked hole against this ledger and compares named checkpoints against Lean's transitive axiom analysis. The last command is a release gate. It **currently exits with failure** by design. Run `lake build` after editing sources so the audit sees current module files.

[Audit.lean](../scripts/Audit.lean) uses `Lean.collectAxioms` on declarations in the project namespaces. It permits the usual `propext`, `Quot.sound` and `Classical.choice`, along with `sorryAx` for development. The [source check](../scripts/check.py) rejects unmarked holes and explicit axiom declarations. This is a regression aid. It cannot establish consistency of class assumptions, adequacy of an operational model, or the impossibility of metaprogramming tricks. To inspect a theorem interactively, import its module and run `#print axioms LaterFree.Examples.twice` or `#print axioms LaterFree.wp_unfold`.
