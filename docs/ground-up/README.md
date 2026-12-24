# Noel from the Ground Up

*A later-free concurrent separation logic for higher-order state and recursion*

[Read the article (PDF)](noel-from-the-ground-up.pdf) · [Typst source](main.typ) · [References](references.bib)

Iris uses step-indexing to model resources that refer to logical assertions and to reason about recursive programs. Noel treats these problems independently. The article develops both constructions in Lean, starting from the basic connectives of separation logic and a small-step account of program execution.

## Reading the article

The [introduction](01-introduction.typ) shows how the later modality affects both proofs and specifications in Iris. Two proofs of the same atomic read illustrate where a later credit enters a proof. Two libraries exchanging a resource illustrate why the timing of agreement matters to their clients. The introduction traces Noel's origins to an effort to reimplement Rattle's program logic in Lean and explains how treating procedure specifications as assertions led to a language-independent logic.

* **Invariant registries and assertion storage.** Two threads can share a handle to [a single bit](02-resources.typ) even though only one can own the cell. The section on [formulas and semantic assertions](03-formulas.typ) explains how to describe the bit before constructing the space of assertions.
* **Supported and exact representations.** A [lock](04-representation.typ) separates the ownership it must transfer from a contract that all its clients can share. [Invariant access](05-invariants.typ) puts the two back together. [Saved propositions](06-ghost-state.typ) show why recognizing the same assertion across two independent interfaces requires a more precise representation.
* **Open weakest preconditions and recursion.** [Weakest preconditions](07-program-logic.typ) distinguish safety from termination. A [tree copier](08-callbacks.typ) passes its own specification to a library before it has finished proving it. [Coinduction up to proof closure](09-recursion.typ) explains how to discharge the assumption.
* **Reentrant callbacks and logical atomicity.** A [reentrant worker](10-worker.typ) has to claim the resources its job needs and justify a call back into the worker. [Logical atomicity](11-atomicity.typ) distinguishes recovering a resource after an aborted attempt from justifying a recursive retry. The [discussion](12-discussion.typ) describes the costs and limits of both constructions.

The appendices collect the [notation](notation.typ), a [guide to the formalization](declarations.typ) with bounded execution results, and [supporting proofs](supporting-proofs.typ). Appendix C starts with a concrete separation result. An invariant can be allocated from the empty resource even though no formula denotes its body exactly.

## Build the PDF

From this directory, using Typst 0.15.1, run

```sh
typst compile --font-path fonts --ignore-system-fonts --creation-timestamp 1797984000 main.typ noel-from-the-ground-up.pdf
```

The source uses the serif and math fonts built into Typst. For code and declaration names, the local [CMU Typewriter Text Regular](fonts/cmuntt.otf) comes from [Computer Modern Unicode 0.7.0](https://ctan.org/pkg/cm-unicode) under the [SIL Open Font License 1.1](fonts/OFL.txt). The build needs no system font installation. The fixed timestamp makes the build reproducible with the same compiler. Compile `main.typ` for the cross-references and bibliography. The notation appendix belongs to that document. Keep any standalone extract local to your writing environment.

[Layout](layout.typ) controls page geometry, floats and the spacing of inference rules. [Symbols](symbols.typ) defines the mathematical alphabet and shared notation. Each figure lives beside the text that introduces it.

## Finding a rule

The names in the text link to the rules in the figures. The rules are grouped by the judgment they justify.

* [Assertions](03-formulas.typ) cover separation, ownership, updates and persistence. [Representation](04-representation.typ), [invariants](05-invariants.typ) and [saved propositions](06-ghost-state.typ) explain which resources are needed for storage.
* [Closed WP and TWP](07-program-logic.typ) admit unfolding in both directions. [Open WP](08-callbacks.typ) permits a step into the judgment. [Discharge](09-recursion.typ) explains when the reverse direction becomes available.
* [HeapLang](10-worker.typ) derives rules for individual instructions from the language-independent logic. The [atomic client rules](11-atomicity.typ) describe both direct and shared ownership.

## Check the formalization

The paper refers to [Noel at c86decb](https://github.com/Wybxc/Noel/tree/c86decb559b8b53569e328f434a4b8ebd1f15f5d) and its pinned dependency [Jingle at efa9217](https://github.com/Wybxc/Jingle/tree/efa9217abc0a561fed817b10137371bc76dccb14). The Lean library, examples and tests are covered by the [project checks](../ProofStatus.md). The declarations in the appendix are starting points for reading the proofs. Read each statement for its assumptions.

Six Lean files accompany the article.

* [BaseRules.lean](BaseRules.lean) proves each rule in the figure on the affine assertion model. Each Lean name replaces the hyphens in the printed rule name with underscores.
* [Correspondence.lean](Correspondence.lean) derives the continuation forms of the HeapLang rules, both cut rules and the slot triples. It checks the packing equivalence, ordinary and atomic triple validity, the one-step transformer, open weakest preconditions and atomic updates.
* [Hidden.lean](Hidden.lean) proves a variant of the slot invariant with the existential inside the occupied branch. The implemented [slot](../../Examples/HeapLang/Once/Store.lean) hides the witness outside the invariant.
* [Separation.lean](Separation.lean) constructs the invariant in Appendix C.1 and rules out an exact formula for its body.
* [Respect.lean](Respect.lean) proves the equivalence with the order-theoretic formulation of weak respectfulness.
* [Sequencing.lean](Sequencing.lean) uses the actual proof rules on a machine with one transition. It refutes ordinary compatibility for the combined rules and the bound with saturated residuals for sequencing alone. It also proves the latter bound for the full set of rules in every world.

Run the following checks from the repository root on a revision containing the article.

```sh
lake build --wfail Noel Examples
lake env lean -DwarningAsError=true docs/ground-up/BaseRules.lean
lake env lean -DwarningAsError=true docs/ground-up/Correspondence.lean
lake env lean -DwarningAsError=true docs/ground-up/Hidden.lean
lake env lean -DwarningAsError=true docs/ground-up/Separation.lean
lake env lean -DwarningAsError=true docs/ground-up/Respect.lean
lake env lean -DwarningAsError=true docs/ground-up/Sequencing.lean
```

These files print their axiom dependencies and sit outside the three library roots audited by the project workflow. To reproduce the finite search counts in Appendix B, run `lake env lean Tests/Execution/Programs.lean` on the [execution tests](../../Tests/Execution/Programs.lean).
