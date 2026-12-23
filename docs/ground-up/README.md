# Noel from the Ground Up

[Read the paper (PDF)](noel-from-the-ground-up.pdf) · [Typst entry point](main.typ) · [References](references.bib)

A worker wins a compare-and-swap and takes a closure out of a shared slot. What lets it call that closure? What if the closure calls back into the same slot? The article follows those questions from a client proof through the resource model, program semantics and soundness argument.

## Reading paths

* **Using the logic.** Start with [the two workers](02-tour.typ), then read [their linked implementation](10-linking.typ). The same specification appears as a mathematical rule and as a Lean theorem.
* **Storing an assertion.** Follow [ghost state](03-ghost-state.typ), [formulas](04-formulas.typ), [storage with a supporting resource](05-base-logic.typ) and [invariant access](07-invariants.typ).
* **Using a recursive contract.** Read [the common step operator](06-program-logic.typ), [the closure proof](08-recursion.typ) and [the abortable update](09-atomicity.typ). The comparison-and-swap loop needs both kinds of recursion.
* **Checking a claim.** [Notation](notation.typ) and the [guide to declarations](declarations.typ) are appendices of the paper. The [discussion](11-discussion.typ) separates the established results from open questions.

## Build the PDF

From this directory, using Typst 0.15.1, run

```sh
typst compile --font-path fonts --ignore-system-fonts --creation-timestamp 1797984000 main.typ noel-from-the-ground-up.pdf
```

The source uses the serif and math fonts built into Typst. For code and declaration names, the local [CMU Typewriter Text Regular](fonts/cmuntt.otf) comes from [Computer Modern Unicode 0.7.0](https://ctan.org/pkg/cm-unicode) under the [SIL Open Font License 1.1](fonts/OFL.txt). The build needs no system font installation. The fixed timestamp makes the build reproducible with the same compiler. Compile `main.typ` for the cross-references and bibliography. The notation appendix belongs to that document. A local extract named `notation.pdf` is ignored by Git.

[Layout](layout.typ) controls page geometry, floats and the spacing of inference rules. [Symbols](symbols.typ) defines the mathematical alphabet and shared notation. Each figure lives beside the text that introduces it.

## Check the formalization

The paper refers to [Noel at bd186f9](https://github.com/Wybxc/Noel/tree/bd186f9d5c9b8dbdfbcaf2fe842316b2a069330e) and its pinned [Jingle dependency](https://github.com/Wybxc/Jingle/tree/64ea80e432f74b6391e36314734701c5d4f8b1d8). The Lean library, examples and tests are covered by the [project checks](../ProofStatus.md). The declarations in the appendix are starting points for reading the proofs. Read each statement for its assumptions.

Two Lean notes accompany the article. [Correspondence.lean](Correspondence.lean) derives both slot triples in Carol and checks the closing argument, the storage formulas, the step operator, the program judgment under hypotheses and the atomic update rules. [Respect.lean](Respect.lean) proves the equivalence with the stated order-theoretic translation of weak respectfulness. To check both files, run the following from the repository root on a revision containing the article.

```sh
lake build --wfail
lake env lean docs/ground-up/Correspondence.lean
lake env lean docs/ground-up/Respect.lean
```

Both notes print their axiom dependencies. They are outside the three library roots audited by the project workflow. For the bounded execution counts, see [Tests/Execution/Programs.lean](../../Tests/Execution/Programs.lean).
