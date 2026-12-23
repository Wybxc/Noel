# Noel from the Ground Up

[Read the article (PDF)](noel-from-the-ground-up.pdf) · [Typst source](main.typ) · [References](references.bib)

A worker claims a closure from a shared slot. Calling it requires a private cell, and the closure can call the worker back. The article follows that one call through the resource model, the proof of mutual recursion, and the Lean implementation.

## Reading the article

Start with [the worker's contract](02-tour.typ). It identifies two problems that can be studied independently.

* **Storing an assertion.** The worker needs to match the resource it gets from the slot to a hidden precondition. [Ghost state](03-ghost-state.typ) explains what goes wrong if we give every assertion a name. [Formulas](04-formulas.typ) and [representations](05-base-logic.typ) show why the receipt in the slot needs an exact representation and why a lock can get by with less. [Invariant access](07-invariants.typ) explains what happens to the resource during the comparison.
* **Using a recursive contract.** [Weakest preconditions](06-program-logic.typ) give closed specifications their meaning. [Recursive proofs](08-recursion.typ) start with a tail call and follow a tree copier into a higher-order library. A callback premise shows why the library needs to work under pending assumptions. The proof then establishes when we can discharge those assumptions.

[A reentrant worker in HeapLang](09-linking.typ) brings both arguments back to the slot. It places the two-worker safety theorem beside the bounded execution tests and shows the proof of the worker rule in Lean. [Logical atomicity](10-atomicity.typ) asks what changes when a failed comparison leads to a retry. [The discussion](11-discussion.typ) compares the two techniques with guarded recursion in Iris and describes their limits.

The appendices collect the [notation](notation.typ), [pointers to the Lean declarations](declarations.typ) and [supporting proofs](supporting-proofs.typ) for resource embeddings, substitution, framing and termination of thread pools.

## Build the PDF

From this directory, using Typst 0.15.1, run

```sh
typst compile --font-path fonts --ignore-system-fonts --creation-timestamp 1797984000 main.typ noel-from-the-ground-up.pdf
```

The source uses the serif and math fonts built into Typst. For code and declaration names, the local [CMU Typewriter Text Regular](fonts/cmuntt.otf) comes from [Computer Modern Unicode 0.7.0](https://ctan.org/pkg/cm-unicode) under the [SIL Open Font License 1.1](fonts/OFL.txt). The build needs no system font installation. The fixed timestamp makes the build reproducible with the same compiler. Compile `main.typ` for the cross-references and bibliography. The notation appendix belongs to that document. A local extract named `notation.pdf` is ignored by Git.

[Layout](layout.typ) controls page geometry, floats and the spacing of inference rules. [Symbols](symbols.typ) defines the mathematical alphabet and shared notation. Each figure lives beside the text that introduces it.

## Check the formalization

The paper refers to [Noel at bd186f9](https://github.com/Wybxc/Noel/tree/bd186f9d5c9b8dbdfbcaf2fe842316b2a069330e) and its pinned [Jingle dependency](https://github.com/Wybxc/Jingle/tree/64ea80e432f74b6391e36314734701c5d4f8b1d8). The Lean library, examples and tests are covered by the [project checks](../ProofStatus.md). The declarations in the appendix are starting points for reading the proofs. Read each statement for its assumptions.

Two Lean notes accompany the article. [Correspondence.lean](Correspondence.lean) derives both slot triples in Carol and checks the closing argument, the storage formulas, the one-step transformer, the open weakest precondition and the atomic update rules. [Respect.lean](Respect.lean) proves the equivalence with the stated order-theoretic translation of weak respectfulness. To check both files, run the following from the repository root on a revision containing the article.

```sh
lake build --wfail
lake env lean docs/ground-up/Correspondence.lean
lake env lean docs/ground-up/Respect.lean
```

Both notes print their axiom dependencies. They are outside the three library roots audited by the project workflow. For the bounded execution counts, see [Tests/Execution/Programs.lean](../../Tests/Execution/Programs.lean).
