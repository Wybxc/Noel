# Noel from the Ground Up

[Read the article (PDF)](noel-from-the-ground-up.pdf) · [Typst source](main.typ) · [References](references.bib)

Two workers race to claim a closure. Only the winner may read a private cell, and the closure can call the worker back. The article uses this example to explain two choices in Noel. A library can store a formula before giving it a meaning. A proof can use a contract before establishing it.

## Reading the article

The [introduction](01-introduction.typ) explains how the later modality in Iris addresses both circularities. The [shared job](02-tour.typ) shows why the producer might want to distribute the slot handle and the callback contract separately.

* **Storing an assertion.** The [ghost state model](03-ghost-state.typ) reveals two obstructions to naming arbitrary assertions. The [formula construction](04-formulas.typ) follows one library from an operation on families of assertions to a named resource. The [section on representations](05-base-logic.typ) explains why the slot needs an exact receipt and what a lock can keep in its handle. It also derives a representation for a particular existential over assertions. [Invariant access](07-invariants.typ) shows where the resources go during a comparison.
* **Using a recursive contract.** [Weakest preconditions](06-program-logic.typ) give the semantics of closed specifications. The [recursion section](08-recursion.typ) starts with mutually dependent contracts. A tree copier passes its own contract to a traversal library. A small counterexample explains why a rule that works in a recursive proof can fail a stronger compatibility test.

[The reentrant worker](09-linking.typ) brings these arguments together in HeapLang. It separates safety of the whole pool from a claim about two outcomes held together. [Logical atomicity](10-atomicity.typ) distinguishes recovering resources after an abort from justifying a recursive retry. The [discussion](11-discussion.typ) examines the limits of the two constructions.

The appendices contain the [notation](notation.typ), a [guide to the formalization](declarations.typ) with the bounded execution results, and [supporting proofs](supporting-proofs.typ) for transport, substitution, framing, pool termination, resource laws, closed program rules and mask changes.

## Build the PDF

From this directory, using Typst 0.15.1, run

```sh
typst compile --font-path fonts --ignore-system-fonts --creation-timestamp 1797984000 main.typ noel-from-the-ground-up.pdf
```

The source uses the serif and math fonts built into Typst. For code and declaration names, the local [CMU Typewriter Text Regular](fonts/cmuntt.otf) comes from [Computer Modern Unicode 0.7.0](https://ctan.org/pkg/cm-unicode) under the [SIL Open Font License 1.1](fonts/OFL.txt). The build needs no system font installation. The fixed timestamp makes the build reproducible with the same compiler. Compile `main.typ` for the cross-references and bibliography. The notation appendix belongs to that document. A local extract named `notation.pdf` is ignored by Git.

[Layout](layout.typ) controls page geometry, floats and the spacing of inference rules. [Symbols](symbols.typ) defines the mathematical alphabet and shared notation. Each figure lives beside the text that introduces it.

## Check the formalization

The paper refers to [Noel at bd186f9](https://github.com/Wybxc/Noel/tree/bd186f9d5c9b8dbdfbcaf2fe842316b2a069330e) and its pinned [Jingle dependency](https://github.com/Wybxc/Jingle/tree/64ea80e432f74b6391e36314734701c5d4f8b1d8). The Lean library, examples and tests are covered by the [project checks](../ProofStatus.md). The declarations in the appendix are starting points for reading the proofs. Read each statement for its assumptions.

Four Lean files accompany the article.

* [Correspondence.lean](Correspondence.lean) derives the slot triples and checks the closing argument, storage formulas, one-step transformer, open weakest precondition and atomic update rules.
* [Hidden.lean](Hidden.lean) proves a variant of the slot invariant with the existential inside the occupied branch. The implemented [slot](../../Examples/HeapLang/Once/Store.lean) hides the witness outside the invariant.
* [Respect.lean](Respect.lean) proves the equivalence with the order-theoretic formulation of weak respectfulness.
* [Sequencing.lean](Sequencing.lean) uses the actual proof rules on a machine with one transition. It refutes ordinary compatibility for the combined rules and the bound with saturated residuals for sequencing alone. It also proves the latter bound for the full set of rules in every world.

Run the following checks from the repository root on a revision containing the article.

```sh
lake build --wfail Noel Examples
lake env lean -DwarningAsError=true docs/ground-up/Correspondence.lean
lake env lean -DwarningAsError=true docs/ground-up/Hidden.lean
lake env lean -DwarningAsError=true docs/ground-up/Respect.lean
lake env lean -DwarningAsError=true docs/ground-up/Sequencing.lean
```

These files print their axiom dependencies and sit outside the three library roots audited by the project workflow. To reproduce the finite search counts in Appendix B, run `lake env lean Tests/Execution/Programs.lean` on the [execution tests](../../Tests/Execution/Programs.lean).
