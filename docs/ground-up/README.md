# Noel from the Ground Up

[Read the article (PDF)](noel-from-the-ground-up.pdf) · [Typst source](main.typ) · [References](references.bib)

A worker takes a closure out of a shared slot. To run the closure it needs a private cell, and the closure may call the worker again. The article follows the proof from the first compare-and-swap to the point where the worker can safely make that call.

## Reading the article

Start with [the worker's contract](02-tour.typ). It identifies two problems that can be studied independently.

* **Storing an assertion.** The slot hides the resource it transfers. [Ghost state](03-ghost-state.typ) explains why naming arbitrary assertions is problematic. [Formulas](04-formulas.typ) and [representations](05-base-logic.typ) distinguish naming an assertion from making it available through [an invariant](07-invariants.typ).
* **Using a recursive contract.** A job can rely on the worker's specification while its own proof is still open. The section on [weakest preconditions](06-program-logic.typ) gives the semantics of a closed specification. The section on [recursive proofs](08-recursion.typ) explains how a higher-order library can accept a pending callback and how the proof discharges the assumption.

[The HeapLang implementation](10-linking.typ) brings these arguments together and shows the worker's rule in Lean. [Logical atomicity](09-atomicity.typ) uses a retry loop to distinguish restoring a client's resources from justifying a recursive call. [The discussion](11-discussion.typ) compares these constructions with related work and describes their limits.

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
