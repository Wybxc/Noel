# Noel, a later-free separation logic for Lean

**Implementation design · 23 December 2026 · Lean 4.34.1**

The primary test is whether a library author can write a contract once and a client can apply it without knowing how the library is verified. The first release uses **one semantic weakest precondition over actual small steps**, **one contract eliminator** and **[Jingle](https://github.com/Wybxc/Jingle) as the proof mode**. A closure passed as an argument, read from a cell or supplied by another module is called in exactly the same way.

The initial safety target is partial correctness of higher-order, concurrent programs with sequentially consistent memory. The semantics is expressible in classical higher-order logic. Lean supplies the implementation, notation and interactive tooling. The first release has no step index in resources or assertions, no later obligations, no global contract-registration phase and no general Löb rule.

**Status.** The [proof overview](ProofStatus.md) covers the concrete Vault, both fixed points, derived program rules, recursive closure, concurrent safety, strong termination and the linked examples. [Modular libraries](ModularLibraries.md) describes the integrated library interfaces and Lean examples. Full expressive equivalence with Iris remains an open question.

The companion [design and implementation boundary](DesignAndEffort.md) distinguishes the fixed mathematical choices from work that can proceed within those choices. The latter includes designing intermediate lemmas.

The [roadmap](Roadmap.md) connects this first target to strong total correctness, fair scheduling, liveness and weak memory. The least solution of the same step operator is implemented as `twp`.

## Reading guide

| If you are… | Start with |
|---|---|
| Writing a specification | [1. The client experience](#1-the-client-experience) and [3. Contract language](#3-contract-language) |
| Deciding whether to adopt the design | [2. Decision experiment](#2-decision-experiment) and [4. Stored callbacks](#4-stored-callbacks) |
| Implementing tactics | [5. Proof mode](#5-proof-mode) and [6. Feedback for authors](#6-feedback-for-authors) |
| Implementing semantics | [7. Resource model](#7-resource-model), [8. Invariants](#8-invariants) and [9. Open WP](#9-open-wp) |
| Checking soundness | [10. Recursion and linking](#10-recursion-and-linking) and [11. Adequacy](#11-adequacy) |
| Planning delivery | [12. Implementation order](#12-implementation-order), [13. Acceptance tests](#13-acceptance-tests) and [14. Reproduction](#14-reproduction) |
| Tracing a decision | [15. Source map](#15-source-map) |

**Notation.** In equations, `A` is the assertion type, `P ⊢ Q` is a Lean proposition, `P -∗ Q` is an assertion, `⌜p⌝` embeds a Lean proposition, and `U(E,F,P)` is a mask-changing update. `□` marks reusable information. `∗` combines separately owned resources. `⊤ₘ` is the full mask. Code labelled **checked** elaborates in the repository with the pinned dependencies. Other examples specify the target syntax or mathematical interface.

## 1. The client experience

### An unknown callback used twice

A callback preserves the caller's predicate `P` whenever it returns. The [client](../Examples/Twice.lean) has no access to the implementation. Here it is in a fresh file.

```lean
import Noel

open Noel.Carol Noel.Carol.Local

variable [c : Logic]

abbrev Preserves (f : Val → Expr) (P : Val → Assertion) : Assertion :=
  ∀ x, { P x } (f x) { y => P y }

variable (f : Val → Expr) (P : Val → Assertion) [c.lang.HasSeq]

theorem twice (x : Val) :
    Preserves f P ∗ P x ⊢ WP (f (f x)) { y => P y } := by
  iintro ⟨#Hf, Hx⟩
  wp_apply Hf using [Hx] as y Hy
  iapply Hf
  iexact Hy
```

The local environment `[c : Logic]` fixes the language, the assertion type and its laws, the interpretation of machine states and the pending specifications. A particular language supplies `[c.lang.HasSeq]`, including the evaluation-context laws and a real step from a finished operand into its continuation. In this program position `f (f x)` elaborates to `seq (f x) f`. Carol applies `Hypotheses.focus`. Its continuation rule works in every proof environment.

The first line opens the specification and separates its input. The second line chooses the first call, passes exactly `Hx` to it, and names its result. The remaining two lines reuse the same specification. An author never supplies a formula code, a contract ID, an execution bound or a proof that a functor is contractive.

After `wp_apply` the [proof-state regression](../Tests/Display.lean) checks exactly this logical context.

```text
□Hf : ∀ x, { P x } (f x) { y => P y }
∗Hy : P y
⊢ WP (f y) { y => P y }
```

`Hx` is gone. `Hf` can be specialized again. The result binder `y` is a Lean local and can be passed directly to Lean terms.

### A callback obtained from storage

The library that installs a callback provides a *representation predicate* `R` and a proved elimination lemma `realize : R ⊢ Preserves f P`. Once the client has obtained `R`, the only extra step is the ordinary application of that lemma. The script takes `realize` as a premise and uses the checked context rule for sequencing.

```lean
theorem fromStoredData (R : Assertion)
    (realize : R ⊢ Preserves f P) (x : Val) :
    R ∗ P x ⊢ WP (f (f x)) { y => P y } := by
  iintro ⟨HR, Hx⟩
  icases realize $$ HR with #Hf
  wp_apply Hf using [Hx] as y Hy
  iapply Hf
  iexact Hy
```

For an actual shared cell the library must first close its invariant. It may retain a copy of a persistent descriptor. It cannot consume linear invariant contents and pretend they were also restored. [Section 4](#4-stored-callbacks) gives the concrete representation and proof obligations.

### What counts as easy to use

1. A client with a semantic specification can call an unknown function immediately.
2. A reusable contract is an ordinary Lean definition returning an assertion. A library can change its representation without changing client scripts.
3. The common proof of a call has one command for focusing, instantiating, supplying the precondition and binding the result. Explicit resource names always override inference.
4. A user who needs a special contract can use raw BI connectives. Every custom tactic has a public theorem-level expansion.
5. A failed tactic leaves the goal unchanged. The error identifies the failing contract clause, resource, mask or program position.
6. Only authors implementing storage abstractions must supply encodings. Only authors implementing recursion must prove progress. Neither obligation is passed to ordinary clients.

These goals guide future experiments. Evaluate the specification and proof together, including any example-specific automation.

## 2. Decision experiment

The decision was between requiring a registered specification at every call and applying a first-class WP hypothesis. The question was whether registration earns its cost for an unknown callback.

### Finite semantic comparison

[The finite Lean model](../Tests/Decision.lean) enumerates two code positions, each with twelve possible bodies, a cell containing a function identifier, and a Boolean return value. The bodies include return, fault, direct and indirect calls, a write followed by a call, demonic choice and a return through Boolean negation. The negating continuation makes one family of calls non-tail-recursive. Every program is queried at both entries, both initial cell values and all four sets of acceptable results.

The direct calculation starts from all queries and iterates a monotone one-step transformer downwards. An independent forward search rejects any finite path to a fault or disallowed return. The forward search records the parity of suspended negations. This is exact for this toy language because all return continuations compose to identity or negation.

| Observation | Result |
|---|---:|
| Programs / distinct queries | 144 / 2,304 |
| Queries accepted by the greatest fixed point | 1,408 |
| Disagreements with forward search | 0 |
| Queries accepted by the least fixed point | 360 |
| Disagreements with a table containing every admissible row | 0 |
| Safe queries discharged after withholding code 1's rows and pruning invalid dependencies | 432 |
| Safe queries left without a table justification in that run | 976 |
| Post-fixed singleton or pair certificates checked successfully | 3,512 |

The complete table is deliberately given the semantic answer. This establishes an upper bound. Inferring those rows is a separate problem. The missing-row test deliberately withholds information. Of the 976 losses, 704 are queries at the hidden entry itself and 272 are clients at the other entry. No representational impossibility follows. The result isolates the extra interface obligation introduced by mandatory lookup. In a separate negative case, a forged row for a wrong return passes lookup and fails the body check.

### Open implementations under an equal contract

A second test hides entry 1 and gives the caller a contract that promises one of the four postconditions for both starting cell values. For every choice of visible body and contract, enumerate the compatible hidden bodies and check the visible queries in **all** resulting programs. Each set of compatible bodies is nonempty. Independently, compute the greatest solution for the visible body with only the contract and consequences of that contract available at the hidden boundary.

| Promised returns at entry 1 | Compatible program pairs | Visible queries justified out of 96 |
|---|---:|---:|
| None, so any return violates the postcondition | 59 | 68 |
| Only zero | 78 | 52 |
| Only one | 77 | 52 |
| Either Boolean | 110 | 44 |

The two answers agree on all 384 queries, including the 216 robust ones. Programs with the same pair of bodies can be compatible with several contracts. Each contract is a separate test. The calculation uses the same information that a table populated with a justified row would have. For this language a callback assumption suffices. The experiment says nothing about completeness for arbitrary code, higher-order storage, ghost updates or concurrent schedules.

### Client effort

In [Twice.lean](../Examples/Twice.lean), the proof of `twice` uses four tactic lines. The same commands work after eliminating a representation predicate. [Carol.lean](../Tests/Carol.lean) checks rollback on incorrect or duplicate selections, disappearance of consumed resources and a one-shot specification with two spatial inputs. In [HeapLang](../Noel/HeapLang/Notation.lean), the same notation calls a closure carrying a code label and an environment. The [execution check](../Tests/Execution.lean) verifies that a successor callback is invoked at `x` and `x + 1` and that the machine returns `x + 2`.

**Decision.** Implement the direct WP. Eliminate registration from the call rule entirely. A descriptor in storage is ordinary data with a theorem about it. A cyclic collection of implementations needs a simultaneous proof of that theorem. An unverified table cannot produce a logical assumption.

This single choice also fixes the role of Program Logics à la Carte. Use its discipline for transferring a *linear* continuation through a local rule. Use the source language's real reductions as progress. There is no ITree interpreter, second WP, artificial step event or effect-elimination pipeline in the implementation. The finite experiment did not compare all possible ITree models. The additional justification for small steps is that the chosen reference language already exposes the reduction boundary we need. See [PLàC §§3, 4, 6.1](https://maxv.dk/program_logics_a_la_carte.pdf#page=11).


## 3. Contract language

### A small public vocabulary

The [client guide](Carol.md) gives executable examples. Use ordinary Lean declarations in the scope `Noel.Carol.Local`. Use `[LogicFor w]` to share a concrete program environment with all parameters, premises and results. Use `closed w => J` to fix one judgment to the completed interpretation. A [local interpretation](../Noel/Carol/Logic.lean) supplies the world `w` and pending specifications. `w` fixes the language, the state interpretation and the postcondition for forked threads. With no hypotheses the judgment reduces to `wp w`. Under hypotheses it uses the local closure. Total correctness always uses the least fixed point at `w`.

| User form | Meaning | Purpose |
|---|---|---|
| `WP e { v => Q v }` | `σ.judges ⊤ e Q` | A first-class safety assertion |
| `WP e @ E { R }` | `σ.judges E e (fun _ => R)` | An explicit mask and an ignored result |
| `TWP e @ E { v => Q v }` | `twp w E e Q` | Strong termination |
| `{ P } e { v => Q v }` | `□ (P -∗ WP e { v => Q v })` | A reusable contract |
| `TOTAL { P } e @ E { R }` | `□ (P -∗ TWP e @ E { R })` | A reusable total contract |
| `∀ x, { P x } (f x) { v => Q x v }` | A family of boxed wands | A reusable callback |
| `P -∗ WP e { v => Q v }` | A spatial wand | A one-shot callback |
| `ATOMIC ⟨ x => α x ⟩ e @ D ⟨ β x \| r x ⟩` | A wand from a client update to WP for every postcondition | A [logically atomic contract](LogicalAtomicity.md) |
| `P ⊢ WP e { v => Q v }` | Lean proposition about entailment | An implementation theorem |
| `inv N P` | A persistent invariant with body `P` | Shared protocols |
| `own γ x` or `own γ o Φ` | Named ownership, with an optional family of assertion arguments | Linear or persistent according to the algebra |
| `saved γ P` and `savedPred γ Φ` | Agreement on an assertion or predicate | Reconcile an existential with a caller's private specification |
| `P ∗ Q`, `P -∗ Q`, `⌜b⌝`, `∃ x, P x` | BI connectives | Resource composition, implication, facts and witnesses |

All four program forms share the same postcondition grammar and optional `@ E`. An omitted mask is full. Parenthesize an application such as `(f x)` and a compound mask such as `(⊤ \ nclose N)`. A postcondition `{ Q }` is constant, so a function `Q` must be applied as `{ v => Q v }`. Lean binders outside the entailment select parameters of the theorem. BI binders in a contract let the caller specialize it. A logical return witness belongs under an existential in the postcondition. Boxing is always explicit.

The [application elaborator](../Noel/Carol/Application.lean) runs only in the four program slots and in an explicit `program(…)`. Ordinary Lean applications take priority. A language can implement `Local.Calls` to interpret a value as a unary call target. With `HasSeq` a computation in argument position becomes a sequence whose continuation is the callee. For example, `h (g (f x))` becomes `seq (seq (f x) g) h` when each call takes a value and produces a computation. The elaborator preserves the spelling of nested applications for the proof-state printer. No global function coercion is installed.

One cut principle suffices for each correctness mode. For a legal evaluation context `K` and expression `e`, write `K[v]` for `K[ofVal v]`.

```text
wp_cut
  WP(E,e,Q) ∗ (∀ v, Q(v) -∗ WP(E,K[v],Φ)) ⊢ WP(E,K[e],Φ)
```

For the empty context, take the continuation through `wp_value`. The caller keeps all resources outside the chosen precondition. Currying and boxing this rule gives a reusable continuation-style interface for clients that prefer it. There is no separate CPS contract type.

### Checking the program environment

A world fixes the language and state interpretation. It does not determine the pending specifications. Two values of `LogicFor w` can therefore give the same program two different safety judgments. Ordinary Lean instance search can pick the more recent of two such parameters. The [control case](../Tests/Modularity/Environment.lean) checks that behavior outside Carol's scope.

`AssertionLogic A` collects the model laws used by Carol. In the standard model, testing a predicate on the resource core commutes with both quantifiers. Weakening follows from `emp` holding everywhere. The masked update supports a basic update at any fixed mask. Lean recovers these instances through the packed logic or the concrete model. A program operation such as sequencing instead depends on the chosen language. HeapLang supplies its implementation and evaluation rules once. A generic theorem about nested calls can require `[c.lang.HasSeq]` without strengthening WP.

[Carol](../Noel/Carol/Logic.lean) uses one comparison for the two views. A packed `c : Logic` contributes `c.context : LogicFor c.world`. A request for `LogicFor w` only considers local environments with definitionally equal indices. A request for `Logic` has no index. A local binding may select an interpretation, provided the chosen instance agrees with that binding. Otherwise Carol requires an unambiguous choice. This prevents a direct packed instance from silently overriding a different indexed selection.

* [WP, TWP and the triples](../Noel/Carol/Notation.lean) resolve their environment before reading the program and postcondition.
* A named specification is an ordinary Lean function. When there are several local program instances, a scoped term elaborator checks the synthetic instance arguments in identifiers, applications and projections. It lets the registered elaborators construct the term. An explicit instance passes through unchanged. Checking the elaborated argument also catches an instance placeholder in an explicit application.
* Passing a whole [map law](../Examples/HeapLang/Map/Client.lean) to a polymorphic consumer can introduce a fresh implicit lambda under an outer parameter for the same world. The expected result can identify the new parameter. Carol replaces the inserted instance with a fresh metavariable that instance search cannot fill, then checks whether unification with the expected type recovers that exact parameter. The trial cannot assign the caller's metavariables.

This check runs during term elaboration. A [regression](../Tests/Modularity/Environment.lean) disables Lean's information tree and still rejects an ambiguous callback. A proof can catch the failure with `fail_if_success`. The check adds no parameter to a library theorem. A provider still has to quantify over `[LogicFor w]` to work under future recursive assumptions.

The [printer](../Noel/Carol/Display.lean) checks a short local binding in the scope in which it will be read. A packed instance can require the full binding, and a record literal can need a type annotation to recover its world. The readback tests parse printed goal text, elaborate it with only `Prop` as the expected type, reject unsolved arguments and compare the result with the original goal by definitional equality.

The check covers local environment parameters under `open scoped Noel.Carol.Local`. It leaves global instance registration, direct calls to Lean's meta-level instance synthesizer and specialized elaborators that build expressions themselves outside its scope. It is a diagnostic for ordinary client terms. The kernel checks the resulting term and [Canon](../Noel/Canon/Soundness.lean) justifies closing pending specifications independently.

### Contract examples

The following are illustrative specifications for a larger heap language. Symbols such as `load` and `intV` are its constructors.

```lean
variable [c : Logic]

abbrev Reader (read : Expr) (l : Loc) : Assertion :=
  ∀ n, { l ↦ intV n } read { v => ⌜v = intV n⌝ ∗ l ↦ intV n }

abbrev UseOnce (k : Val → Expr) (ticket : Assertion) : Assertion :=
  ∀ x, { ticket } (k x) { v => ⌜v = x⌝ }

abbrev Maker (make : Expr) (P : Val → Assertion) : Assertion :=
  { emp } make { f => ∀ x, { P x } (app f x) { v => P v } }
```

`Reader` preserves the cell on each call. `UseOnce` consumes the input ticket. `Maker` returns a function with a reusable semantic contract, even if the code was created dynamically. No storage witness is required for any of these first-class postconditions.

The [scoped macros](../Noel/Carol/Notation.lean) use transparent abbreviations so [Carol's printer](../Noel/Carol/Display.lean) can recognize a triple after introducing a boxed hypothesis. A wand written by hand stays a wand. The printer also recovers WP or TWP after a semantic rule has removed the abbreviation. It checks the active interpretation before hiding its arguments. The [four integration snapshots](../Tests/ExperimentDisplay.lean) exercise this path with a library callback, a stored contract, a loaded code pointer and a fork.

### Authoring conventions

* **Transparent specifications** use `abbrev`. Proof mode can see logical binders without unfolding the program or heap. The declaration itself suffices for a reusable interface.
* **Abstract predicates** are regular `def`s. Export their public laws, including persistence and the elimination lemma when appropriate. Proof search does not unfold an abstract implementation by default.
* **Preconditions with pure clauses** use `⌜b⌝ ∗ P`. The application tactic turns `b` into a Lean goal and retains the spatial split. A pure fact never gives permission to copy a heap assertion.
* **Several applicable specifications** are ordinary named theorems. The user chooses the lemma explicitly. No global priority among competing contracts is needed.
* **Polymorphic clients** quantify over `P : Val → Assertion`, `Φ : Val → Assertion`, or whole contract assertions. The only restriction on a postcondition is its Lean type. In particular it can itself contain WP.

### A realistic client proof

A framed client starts with an extra assertion `R`, which can be a second cell. The [README](../README.md) gives the complete script. The proof uses the checked bind rule.

```lean
theorem twice_frame (x : Val) (R : Assertion) :
    Preserves f P ∗ P x ∗ R ⊢ WP (f (f x)) { r => P r ∗ R } := by
  iintro ⟨#Hf, Hx, HR⟩
  wp_apply Hf using [Hx] as y Hy
  wp_apply Hf using [Hy] as r Hr
  iframe
```

The first call leaves `HR` in the continuation. The second uses postcondition transformation to expose `P r ∗ R`. The context, frame lemma and type of `r` are all inferred.

## 4. Stored callbacks

### The representation boundary

A library publishes a predicate on values and a rule that turns this predicate into an ordinary contract. A client can invoke the result without knowing whether the library used a cell, a name, or a closure record. The [reference example](../Examples/HeapLang/Landin.lean) uses this pattern.

```text
loaded(r,f) = ⌜f = clos(r)⌝ ∗ inv (callbackNamespace r) (Cell r)
realize     : loaded(r,f) ⊢ ReturnsZero(f)
```

The cell holds a closure that captures its own address. The invariant records the exact closure. Its entry equation connects that closure to executable code. A different library can keep a boxed callback with a linear resource, as in [the spin lock](../Examples/HeapLang/Lock.lean). Both interfaces return semantic assertions.

### Concrete cyclic case

[The Lean experiment](Modularity.md#a-recursive-pointer-stored-in-a-reference) connects a write and a private invariant to a complete dispatch client. Its [entry family](../Examples/HeapLang/Landin.lean) accepts an arbitrary next argument. The checked physical safety theorem constrains the result whenever the computation returns.

Take a reference `r` containing a function. Let `clos(r)` be code that returns zero on zero input and otherwise loads the function from `r` and calls it. For simplicity `n` ranges over natural numbers. The operational semantics gives any application of the closure one actual entry step.

```text
Cell(r)  = r ↦ clos(r)
I(r)     = Inv (callbackNamespace r) (Cell r)
loaded(r,f) = ⌜f = clos(r)⌝ ∗ I(r)
ReturnsZero(f)  = ∀ n, { emp } (app f (natV n)) { v => ⌜v = natV 0⌝ }
```

The cell body uses physical ownership. The load rule supplies equality with the stored closure. The private predicate `loaded` can in turn be installed using the persistence of the handle. The proof in Lean checks `Storable (loaded a f g) (loaded a f g)`. It makes no assertion about changing the witness of a stored existential to an arbitrary new one.

To prove `loaded(r,f) ⊢ ReturnsZero(f)`, seed the recursive proof with precondition `I(r)` for every input. After the concrete entry reduction, the recursive case opens `I(r)` for the load, obtains the equality, closes with the unchanged contents and invokes the recursive contract on the next input. The partial proof does not use the numerical decrease. Substituting a nondecreasing call still proves the conditional postcondition, but establishes no termination claim. Replacing the base case with a wrong return must fail.

This is a concrete version of the cycle tested by Nola's Landin example. The solution is deliberately asymmetric. Operational recursion is admitted by a theorem about actual reductions. The storage code denotes a resource with a nonrecursive definition. A negative occurrence of a semantic specification in a client assumption remains a normal BI implication.

### Reading a shared dispatch cell

Here is the [reference provider](../Examples/HeapLang/Landin.lean) in its file context. `fetch` is the atomic read that restores the row. `realize` uses the already closed recursive specification. `loadCallback` connects a loaded value with that descriptor. The section variable `code` supplies `∀ a n, p.code tag a (.nat n) = some (rhs next a n)`.

```lean
theorem loadCallback (a : Val) :
    closed (world p.code) => ref a (.closure tag a) ⊢
      WP (Expr.load a) { g => ReturnsZero g } := by
  wp_closed
  iintro #Hr
  wp_apply (fetch a (.closure tag a)) using [] as g %hg
  iapply (realize code a g)
  iunfold loaded
  iframe #
  ipureintro
  exact hg
```

The [dispatch client](../Examples/HeapLang/Landin/Interface.lean) depends on the returned `ReturnsZero` contract alone. A mutable cell that accepts multiple implementations would need a uniform family of descriptors and a realization theorem valid for every allowed replacement.

### Where a real restriction remains

A client can keep an arbitrary boxed specification on the handle side of a [packed invariant](Modularity.md#a-spin-lock-with-an-abstract-payload). The row itself still needs a code. The initializer supplies `Storable P P`. Publishing a fresh agreement name requires the stronger `Storable P`. No inference rule quotes arbitrary predicates, updates or WPs.

This is an explicit loss relative to some Iris interfaces. Measure it by testing whether an existing client must change its public preconditions. Do not hide the limitation behind failed typeclass search. Nola §4 explains why the unrestricted later-free storage rule is dangerous, including a paradox involving view shifts alone. [Nola §4](https://shiatsumat.github.io/papers/pldi2025-nola.pdf#page=13)


## 5. Proof mode

### Reuse decision

Use [Jingle](https://github.com/Wybxc/Jingle) for the BI laws and tactics. Jingle adapts the proof engine from [Iris-Lean](https://github.com/leanprover-community/iris-lean) under the Apache 2.0 license. Keep its Lean locals, intuitionistic hypotheses and spatial hypotheses, its selection and intro patterns, and its existing tactic names. The [Iris in Lean paper, §3.1](https://arxiv.org/pdf/2609.24252#page=4) describes the typed hypothesis tree and proof-producing implementation. [MoSeL](https://iris-project.org/pdfs/2018-icfp-mosel-final.pdf) explains the separation of tactic behavior from modality laws.

Rattle's `SepScript` is a useful operational specification for this UI. A step takes named inputs, returns named outputs and preserves everything else via a separation theorem. The Lean implementation uses `Hyps` and `IVarId` for that job. It never maintains a second string-indexed proof context.

### Shared BI and imports

The [shared operations](https://github.com/Wybxc/Jingle/blob/main/Jingle/BI/Base.lean) give entailment, propositional connectives and both residuals. The separate `Jingle.Quantifiers` class supplies set-indexed bounds. The separating monoid laws hold up to mutual entailment. [Noel.BI](../Noel/Core/BI/Base.lean) combines these operations with bounds and antisymmetry so fixed point equations can be stated as Lean equalities. Its operations are Jingle declarations, including in indexed families. A separating conjunction in a semantic theorem and one in a proof goal have the same head. One rule covers both.

The same sharing applies to the proofs. Noel uses Lean `export` to make the [basic laws](https://github.com/Wybxc/Jingle/blob/main/Jingle/BI/Laws.lean) and [derived laws](https://github.com/Wybxc/Jingle/blob/main/Jingle/BI/DerivedLaws.lean) available under `Noel.BI`. For example, `Noel.BI.sep_mono` resolves to `Jingle.BI.sep_mono`. Write `BI.sep_assoc.mp` for an entailment and `BI.sep_assoc.to_eq` for a rewrite that needs extensionality.

* [Fiber](../Noel/Core/Fiber.lean) uses `forall_intro` and `exists_elim` with only entailment and indexed bounds. The fixed point definitions remain independent of spatial connectives.
* [Vault](../Noel/Vault/Representation.lean) chooses a code and relates its interpretation to the original assertion using Jingle's boxed `wandIff`. The [storage rules](../Noel/Vault/Storage.lean) combine the two conversions using ordinary BI laws.
* [Mask reservation](https://github.com/Wybxc/Jingle/blob/main/Jingle/BI/Updates.lean) supplies the right to restore a mask as a separate spatial resource. Noel uses it in step rules and implements the mask protocol for its own store.

| Requirement | Provider | Use |
| --- | --- | --- |
| BI laws | `Jingle.BI` | Linear reasoning and framing |
| Indexed bounds | `Jingle.Quantifiers` via `Noel.Complete` | Logical quantification and fixed points |
| Equality of equivalent assertions | `Noel.Complete` | Recursion and fixed point equations |
| Reuse and weakening | `Persistence` and `BIAffine` independently | Boxed information and discarding spatial hypotheses |
| Updates | `BasicUpdate` and `MaskedUpdate` independently | Resource changes and mask changes |
| Masks and namespaces | `Jingle.Std` | Shared data and set operations |
| Tactics | `Jingle.ProofMode` | Named contexts, rule search, subgoals and proof terms |
| Domain rules | [Carol](Carol.md) | Contracts, Vault instances, program steps and recursive specifications |

Neither a distance structure nor a delay operation is part of this interface. [BI tests](../Tests/BI.lean) check linear reasoning and each update capability separately. They refute the unrestricted rule that would derive any assertion from its reflexivity, using false at the valid unit. A test imports the optional guarded tactic and checks it cannot run without its assumptions. [The dependency test](../Tests/Boundary.lean) lists the BI modules needed by the semantic stack, including the notation used by the laws, and permits Jingle's standard utilities. It checks dependencies in proof bodies and rejects transitive imports of the proof mode, the temporal rules, example models and Carol. The proof engine enters through Carol.

### Contexts and framing

[The fibered model](Fibered.md) gives the precise correspondence, its limits, and a checked counterexample to unconditional framing. [Core/Fiber](../Noel/Core/Fiber.lean) specializes the family model of [Fibered Separation Logic, §§3–6](https://arxiv.org/pdf/2611.08685#page=5) to small Lean types. A predicate in context `Γ` is a function `Γ → A`. Precomposition implements substitution. The quantifiers are adjoints to weakening and equality is a left adjoint to diagonal substitution. All three base-change laws hold by reduction. The generic predicate is `id : A → A`. Contexts, state interpretations, posts and query families use the same function space.

At fixed mask and expression the transformer `W` admits a frame-preserving refinement `core W Φ = ∀ R, R -∗ W (fun v => Φ v ∗ R)`. A frame-preserving transformer `V` refines `W` precisely when it refines `core W`. This theorem and idempotence are checked. The specialized equation `wp_frame_core` follows from the ordinary frame rule. This is a pointwise order-theoretic result. The operational semantics retains small steps, nondeterminism and fork. We do not assume expressions form a strong monad or infer the paper's full categorical equivalence from this specialization.

### The working slice

The [program tactics](../Noel/Carol/Tactics.lean) operate inside the proof mode. `wp_ret` proves a value goal from its postcondition, including under a mask. It reduces the application of the postcondition to the returned value. `wp_apply H using [Hx HR] as v pat` applies a specification at a certified evaluation position or to the whole program. The goal determines the continuation. A completed total specification may also discharge a safety premise at the same mask by `twp_implies_wp`.

| Goal | Call with a continuation | Whole program | Return |
|---|---|---|---|
| Closed WP | `wp_focus` | `wp_wand` | `wp_return` |
| WP under hypotheses | `Hypotheses.focus` | `Hypotheses.wand` | `Hypotheses.ret` |
| TWP | `twp_focus` | `twp_wand` | `twp_return` |

The [search](../Noel/Carol/Focus.lean) follows one chain of [language certificates](../Noel/Program/Context.lean). An instance `EvalFrame L e a K k` selects `a`, proves `K a = e` and supplies `IsCtx K`. On return, `K (ofVal v)` either equals `k v` or reaches it in a certified pure step. The generic sequence instance uses `HasSeq.ret`. A language can expose its own constructors by delegating to that instance, as in [Cell](../Noel/HeapLang/Semantics.lean), or use `EvalFrame.direct` when the result goes straight into the hole. There is no frame for an unchosen alternative or the child of a fork.

For nested contexts `K (J a)` the proof combines both directions of both context laws. The continuation resumes the inner frame and keeps the outer one, yielding `K (j v)`. The [tests](../Tests/Focus.lean) cover the innermost program, an intermediate specification, and failure to find a legal position. Carol tries the deepest position first, works outward and finally tries the entire goal. No extra bind premise is generated for the client. The three sequence-specific rules remain specializations of the focus rules.

The macro uses `ihave` to materialize its argument once, then tries `iapply`, `isplitl` and `iframe` together. It commits only after solving the chosen precondition. This permits a specification for the whole sequence when the head call does not match. A completed safety assertion may enter a local proof through `Hypotheses.known`. There is no promotion to total correctness. The left premise receives exactly the named spatial inputs plus the selected contract. A linear contract is consumed. A reusable contract stays available under its original name. Carol clears any temporary copy before `iintro` and `icases` expose the result. Duplicate inputs, wrong masks and mixing safety with termination are covered by [negative tests](../Tests/Notation.lean).

### Direction for later work

[Carol's storage rules](../Noel/Carol/Storage.lean) feed `inv_open` to the upstream accessor and modal classes. The [registry](../Examples/Directory/Registry.lean) uses `iinv Hr with ⟨#Hk,#HX⟩ Hclose`. Mask side conditions remain Lean obligations. The closing wand consumes the restored body. For recursion the proof environment of Section 10 is local to a group.

When macros stop being sufficient, use [ProofModeM](https://github.com/Wybxc/Jingle/blob/main/Jingle/ProofMode/ProofModeM.lean) and [the Jingle classes](https://github.com/Wybxc/Jingle/blob/main/Jingle/ProofMode/Classes.lean) to produce the same proof terms. A tactic can suggest a split, but it must still construct a proof of the resource partition. Keep inference optional. Explicit names should always work.

## 6. Feedback for authors

Start by testing three mistakes encountered when writing contracts.

* An incorrect spatial selection should leave the original goal intact. Show the requested precondition and the selected resource. Duplicate names are already rejected.
* A missing representation should point to the shared body. An ordinary callback assumption is well formed without a storage witness.
* A recursive call before progress should point to the implementation's entry step. No general Löb tactic is available.

[Carol.lean](../Tests/Carol.lean) and [Vault.lean](../Tests/Vault.lean) check a subset of these boundaries. The current diagnostics mostly come from Jingle. [Carol](Carol.md) documents the supported commands and shows the proof states checked in CI.

## 7. Resource model

### Build the types in one direction

Select a [resource signature](../Noel/Ghost/Signature.lean) `s` first. Each declaration fixes the shape of an operation and its argument positions independently of the eventual code type. The carrier may use its type parameter in either variance.

```text
C = Formula s                         strictly positive children
U = s.Val C                           instantiate the resource algebra
R = Vault.Res U C                     add the invariant table and masks
iProp s = Assertion R                 ordinary semantic predicates
denote : C → iProp s                  interpret the constructors
model s = store denote                obtain wsat and masked updates
```

An invariant code holds a child code. Denotation gives a handle to that child without consulting the table. An operation code passes its children unchanged to `s.emit`. Recursive interpretation follows the logical connectives. This order prevents a circular definition even for `Agreement D`, whose graph has type `D → Prop`.

[Resource.lean](../Noel/Core/Resource.lean) defines the discrete algebra without importing a proof mode. The table works for any `C` and any function `C → Assertion (Vault.Res U C)`. This parametricity is checked independently of the grammar in [Tests/Vault.lean](../Tests/Vault.lean).

### Algebra

Use a total, associative, commutative operation `a ⋅ b` with unit `ε` and a separate validity predicate. Invalid products allow a total operation even for conflicting exclusive ownership. The unit is valid. Validity of a product implies validity of either operand. The total core `c` satisfies `c(a) ⋅ a = a`, `c(c(a)) = c(a)` and monotonicity under extension. Write `a ≼ b` for `∃ f, a ⋅ f = b`. Reduction to a subresource always starts from a valid upper bound.

The library needs the following concrete constructions. Implement them over equality, with no indexed equivalence.

| Construction | Representation and validity | Core |
|---|---|---|
| Product | Componentwise operations and validity | Componentwise |
| Exclusive `X` | Unit, one element, conflict. Combining two non-units is invalid | Unit |
| Agreement `X` | A graph `X → Prop` under union, valid if at most one value is present | Identity |
| [Named bank](ModularLibraries.md#selecting-a-named-resource) | Bounded support on valid maps. Missing entries are absent, and present units retain their names. | Map core over occupied entries |
| Fractional cell | Unit or a positive rational fraction with an agreed value. Sums above one and inconsistent values are invalid | Unit |
| Heap authority | Exclusive authoritative finite heap paired with fractional cell fragments. With authority present, every fragment must agree with the heap at that key | Unit |
| Table authority | Exclusive authoritative finite map paired with finite agreement fragments. With authority present, each fragment must equal its allocated code | Keep the fragments |
| Enabled masks | Sum of indicator functions, pointwise bound of one | Unit |
| Disabled names | Finite-support counts on positive names, pointwise bound of one | Unit |

The [generic heap](../Noel/Ghost/Heap.lean) stores a nonnegative rational weight for each location and value. Composition adds weights. A valid resource has a finite map witnessing every positive weight, with weight at most one. When present, the exclusive authority fixes that witness. This enforces agreement and finite support even when several fragments are combined before meeting the authority. The unit carries zero weight everywhere. A client request for a nonpositive share is invalid.

A vacant location and an occupied location with a full share impose exactly the same condition on an external frame. The frame must own no shares at that address. At all other addresses it need only agree with the old map. `cell_frame` proves this characterization and `change_cell` uses it for insertion, replacement and deletion. The [negative test](../Tests/Heap.lean) supplies a second half as a frame and refutes a nontrivial write through a half share. The heap module imports no program semantics. Only the logical ownership model uses classical equality on values.

[Resource.lean](../Noel/Vault/Resource.lean) implements the following fixed product. Valid finite maps are represented by single-valued graphs with finite key support. Graph union implements agreement and can produce an invalid graph. The exclusive table contains a graph, so different list enumerations of the same table agree. Enabled and disabled ownership use pointwise natural-number counts with pointwise addition. Counts greater than one are invalid. Only disabled support must be finite. The mask passed to `en` is embedded by its indicator function. These choices keep composition total without requiring decidable equality of codes.

The standard resource has the following components.

```text
R = U × Exclusive(Graph Pos C) × Graph Pos C × EnabledMasks × DisabledNames
```

A saved predicate lives in a bank of `U`. No new table component is needed. The [minimal layout](../Noel/HeapLang/Model.lean) supplies a single finite heap bank. [The concurrent counter](../Examples/HeapLang/Atomic.lean) adds a ghost map with Boolean keys to record worker contributions. Each role gets its own bank. `InG` derives both the algebra embedding and storage constructor from a single path. Changing the layout recompiles those instances. Existing allocated handles remain tied to their particular model.

### Assertions and updates

Use `Good R = { r : R // valid r }`. Assertions are upward-closed predicates on this type. Lean proof irrelevance removes any dependence on the proof of validity. Write `P(r)` for satisfaction. Entailment is pointwise implication. Two-way entailment is equality by function and proposition extensionality.

```text
emp(r)         = True
⌜p⌝(r)         = p
own(a)(r)      = a ≼ r
(P ∗ Q)(r)     = ∃ a b, a ⋅ b ≼ r ∧ P(a) ∧ Q(b)
(P -∗ Q)(r)    = ∀ a b, r ⋅ a ≼ b → P(a) → Q(b)
(P → Q)(r)     = ∀ b, r ≼ b → P(b) → Q(b)
<pers> P(r)    = P(c(r))
(|==> P)(r)    = ∀ f, valid(r ⋅ f) → ∃ t, valid(t ⋅ f) ∧ P(t)
```

Satisfaction arguments in these equations are valid resources. The frame `f` may range over all resources. Additive conjunction, disjunction, arbitrary meets and joins evaluate pointwise. Separating conjunction splits ownership. Ordinary conjunction uses the same resource twice. In code, `up p` holds when `p` holds on a subresource. Wand, implication and basic update use this helper. Their displayed predicates are increasing, so the helper is extensionally redundant. For update, when `r ≼ r'`, put the extension into the arbitrary frame and add it back to the output. The updated witness may depend on that frame. This quantifier order is essential for fresh allocation.

The logic is affine. `P ⊢ emp` is always valid. A resource may be discarded but cannot be duplicated without a proof. For example `own(a) ⊢ own(a) ∗ own(a)` needs a suitable duplicability property. A full points-to resource fails it, while a valid agreement fragment is idempotent. The core extracts the part that can survive reuse under `□`. No credit, step bound or index appears in any satisfaction clause.

### Proof obligations at this boundary

[BI.lean](../Noel/Core/BI.lean) proves the complete BI instance and the basic update laws. Composition uses the same external frame twice. Framing adds the held-out resource to the frame passed to the update and splits it back out. The [heap tests](../Tests/Heap.lean) exercise the external frame directly for fractional permissions and address reuse.


## 8. Invariants

### Exactly what can be stored

The [storage judgment](../Noel/Vault/Representation.lean) has two semantic arguments. Its optional second argument defaults to `emp`.

```text
convert(P,c)    = □ ((P -∗ denote c) ∧ (denote c -∗ P))
Storable P H    ⟺ H ⊢ ∃ c, convert(P,c)
Storable P      ⟺ ∃ c, denote c = P
inv N P          = □ ∃ c, convert(P,c) ∗ token(N,c)
```

The second equivalence is the theorem `Storable.exact_iff`. Evaluate the choice at the valid unit. The conversion obtained there holds on every extension. Applying each wand to its argument gives mutual entailment, hence equality of assertions. Conversely an exact code gives the two identity wands. This makes exact naming and resource-dependent installation instances of the same judgment.

For a fixed code the body may be used repeatedly. In `inv_alloc_from` the initializer supplies `H ⊢ P` and `Storable P H`. Both facts hold at the same resource. The core retains the conversion, leaving all of the resource available to establish `P`. Apply one direction of the converter to pay for the stored body. This step uses persistence and never duplicates a linear `P`. The ordinary rule takes `H = P`. The release of a lock needs no new storage evidence.

The standard grammar includes pure propositions, resource atoms, two additive connectives, separation, wand, persistence, natural-number binders and invariant tokens. `Storable (□ P) (□ P)` is available even if `P` contains a WP. Store truth and keep the reusable assertion in the conversion.

The [composition rules](../Noel/Vault/Storage.lean) all use the same meaning of `Storable P H`. Call `H` the support for the choice. It is an assertion available when the representation is chosen.

| Evidence available at installation | What can be represented |
|---|---|
| `Storable P` | `P` under any support, by discarding the support for this choice |
| `Storable P H` and `Storable Q H` | `P ∧ Q`, `P ∨ Q`, `P ∗ Q` and `P -∗ Q` under `H` |
| `Storable P H` and `Storable Q K` | `P ∗ Q` under `H ∗ K` and `P ∧ Q` under `H ∧ K` |
| `Storable P H` | `□ P` under `H` |
| For each natural `n`, `Storable (P n) H` | Both `∀ n, P n` and `∃ n, P n` under `H` |
| For each natural `n`, `Storable (P n) (H n)` | Both binders under `∀ n, H n` |

Why can two operands consult the same input? At each resource satisfying `H`, each choice yields a pair of wands at its **core**. Persistence combines the two pairs there. The binary rule transports both directions, reversing the first conversion for the antecedent of a wand. Constructing the actual payload still needs a separate proof of `H ⊢ P` for the proposed body. In particular the choice rule for `∗` cannot duplicate an exclusive resource.

For a sum, information from whichever branch is initially present may pay for its conversion. The other branch may already have an exact representation. For a binder the choice at each initial resource constructs an entire function of codes. This covers a future close at a different index. A single witness of `∃ n, P n` does not in general give this function. See [replacing a stored callback](Interface.md#replacing-a-stored-callback).

### Extensible ghost cells

The [same declaration](ModularLibraries.md#extensible-ownership-of-formulas) supplies a bank and an atom of the one grammar. A library may introduce an operation with any small type of argument positions. Its payload may use those arguments negatively after syntax formation. The kernel [rejects](../Tests/Positivity.lean) direct recursion through such an algebra. An ordinary algebra has no recursive positions. [The same ownership predicate](../Noel/Ghost/Ownership.lean) covers both cases. `own_plain` removes the vacuous interpretation check. Allocation and updates specialize the same proofs as the assertion-valued operations.

To use a semantic predicate as an argument, `own` selects a code by classical choice and asserts that it denotes that predicate. The fallback for an unrepresentable argument makes this check false. The selection depends on the predicate, independently of the proof of representability. This gives [extensional rewriting](../Tests/Indirection.lean) without assuming injectivity of denotation. The selection is logical and has no executable serialization guarantee. When changing a resource, quantify over one encoding of semantic arguments in both the source and target. This preserves sharing of unchanged arguments and requires no client reference to the internal syntax. [A counter with an assertion argument](../Tests/Ownership.lean) exercises this case.

`savedPred γ Φ` uses agreement on a family of selected codes. `saved γ P` specializes the family to `Unit`. Agreement recovers equality of the meanings. It gives neither ownership of `P` nor a right to call a function. The [slot](Once.md) transfers that resource separately. `Storable (saved γ P)` only lets a client represent the assertion about the receipt. Creating a receipt requires `Storable P`. A [received receipt](../Noel/Ghost/Agreement.lean) itself entails this fact.

### One finite table and two tokens

Let `E` be a mask of enabled names. `en(E)` owns it exclusively. A disabled token `dis(i)` is also exclusive, in its own component. The two kinds do not conflict with one another. The world has one finite table of pairwise distinct names with an authoritative resource. The list representation in the Lean term is interpreted as a finite map, so permutations have equal authority. Define

```text
tok(N,c)  = ∃ i, ⌜i ∈ ↑N⌝ ∗ handle(i,c)
row(i,c)  = en({i}) ∨ (dis(i) ∗ denote(c))
wsat      = ∃ T, ⌜distinct(keys T)⌝ ∗ auth(T) ∗ [∗] (i,c) ∈ T, row(i,c)
pool(E)   = wsat ∗ en(E)
U(E,F,P)  = pool(E) -∗ |==> (pool(F) ∗ P)
```

The left row alternative says the invariant is open. The right one says it is closed. When the scheduler owns the full mask, the left alternative is impossible because its singleton overlaps that mask. This is how the model recovers every shared assertion at a physical scheduling boundary. The table is existentially hidden even when a client has an invariant token. A persistent fragment promises a stable lookup, with no permission to delete or replace a row.

[Update.lean](../Noel/Vault/Update.lean) defines these operations for a generic table. [Invariant.lean](../Noel/Vault/Invariant.lean) selects the canonical interpretation for `iProp s`. A model provider working with another code type can still install `S.updates` locally.

### Allocation, opening and closing

**Allocation** uses `pack` to obtain a code, its persistent conversion and its denotation. Choose a fresh name in the infinite cone `↑N` outside both table keys and disabled support. Extend the authority, create a persistent handle and deposit the disabled token with the body. The public handle hides both the name and the conversion.

**Open.** Require `↑N ⊆ E`. Pick the handle's name `i`. Look up its exact code and use key uniqueness to isolate its row. Split `en(E)` into the singleton, the unused part of `↑N` and the residual mask. The row must be closed by exclusivity of the singleton. Move the singleton into the row. Give the client `P`. Capture the disabled token, the unused namespace, and a copy of the handle in the close wand.

**Close.** The wand receives a replacement satisfying the same body. Look the name up again in the current table. It may have grown. The held disabled token excludes the closed alternative. Recover the singleton, return the disabled token and body to the row, and recombine the enabled tokens. No entire snapshot of the old table is needed.

```text
inv N P     ⊢ U(E, E ∖ ↑N, P ∗ (P -∗ U(E ∖ ↑N, E, emp)))
P           ⊢ U(E, E, inv N P)       given Storable P P
```

[The semantic rules](../Noel/Vault/Invariant.lean) discharge table validity once. The spatial close wand restores the outer mask. Discarding it leaves the namespace unavailable. The atomic [WP rule](../Noel/Program/Invariant.lean) consumes it before returning to the continuation.

### Mask laws and logical atomicity

`Enabled.combine` gives both directions of the split law together with disjointness. To lower a mask to a subset, reserve the difference for the reverse update. For strong mask framing, split off the extra mask on entry. The basic update preserves it. Validity of the output forces disjointness with the new mask. Feed this fact to the conditional result before recombining. Prove transitivity by passing the intermediate pool directly to the next wand. The identity interpretation of the compatibility later makes `except0` elimination a case split with an impossible branch.

Use [the `iinv` proof rule](Carol.md#opening-an-invariant-at-an-atomic-operation) for physically atomic operations. `wp_atomic` and `twp_atomic` share one argument for every fixed point of the physical step operator. A pending judgment has no general elimination rule, so a local claim cannot justify mask change. The [native logical atomicity rules](LogicalAtomicity.md) follow the abstract [atomic accessor](https://github.com/leanprover-community/iris-lean/blob/04b7689c294bb1dd6401e2dd53b337871934ea47/Iris/Iris/BI/Lib/Atomic.lean) with an abort and a commit branch under additive conjunction.

```text
U(Eo,Ei, ∃ x, α x ∗
    ((α x -∗ U(Ei,Eo,Retry)) ∧
     (∀ y, β x y -∗ U(Ei,Eo,Φ x y))))
```

The greatest fixed point of the displayed body supplies `Retry`. The implementation chooses one branch. An unsuccessful CAS restores `α x` and the retry obligation. A successful CAS establishes `β x y` and the client’s postcondition. The external recursive proof justifies another attempt after a physical step. [The CAS loop](../Noel/HeapLang/Modify.lean) implements this contract for both an increment and two stack operations. The [clients](../Examples/HeapLang/Atomic) use sequential and invariant-based rules without access to the loop.


## 9. Open WP

### What “open” means here

The operation `wp w E e Φ` is an element of the assertion algebra. Its postcondition is any function from values into the same algebra. It can occur under a wand, in the antecedent of a theorem, under a logical binder, or inside another postcondition. Clients can reason hypothetically about an unknown function. In particular `P -∗ WP …` is a valid hypothesis with no global declaration step. Openness of the formula language and representability in shared storage are separate properties.

Openness also applies to languages. [Language.lean](../Noel/Program/Language.lean) requires expressions, values, a physical state, value injection and recognition, and a one-step relation with a list of spawned expressions. Value recognition is a partial inverse and values cannot step. A world adds just `state : State → A` and `forkPost : Val → A`. The physical implementation environment is an argument of the language definition. For instance `HeapLang.lang ρ` has a step relation parameterized by an ordinary code map `ρ`.

There is no contract field in `Language`. Missing machine code does not execute by logical decree. [HeapLang.Tests.unresolved](../Tests/HeapLang/Semantics.lean) proves the resulting call cannot step. A theorem about an external symbol quantifies over all actual environments implementing its premise. A single fixed world is shared by the implementation and its client when composing proofs.

### One-step transformer

A query `q` has fields `E, e, Φ`. The recursive variable `X` maps whole queries to assertions. `S` denotes the state interpretation, `Ψ` the child postcondition, `red(e,s)` existence of at least one successor, and `F` the following operator.

```text
children(X, [])        = emp
children(X, e :: es)   = X(⊤ₘ,e,Ψ) ∗ children(X,es)

F(X)(E,ofVal v,Φ)      = U(E,E,Φ v)
F(X)(E,e,Φ)            = ∀ s, S s -∗ U(E,∅,
                            ⌜red(e,s)⌝ ∧
                            ∀ e' s' fs, ⌜step e s e' s' fs⌝ →
                              U(∅,E, S s' ∗ X(E,e',Φ) ∗ children(X,fs)))
                          when toVal e = none

WP(E,e,Φ)              = (ν X. F(X))(E,e,Φ)
```

The pure progress check uses additive conjunction. The pure transition premise uses ordinary implication. A separating wand from an embedded fact can hand the prover an extra resource on a non-affine BI. A small experiment implementing `step_pure` exposed that unwanted requirement. The displayed syntax lets Lean check it on a general BI. Physical state ownership still enters by a wand and the residual threads still use separating conjunction.

The order of obligations is significant. The update that opens the state comes before the universal choice of successor. The client must establish progress and cover every permitted step. Proving one convenient transition does not eliminate a demonic alternative. The update back to `E` returns the new state and splits the resources required by the residual expression and all children. The full mask on each child describes its next scheduled step. The scheduler owns only one concrete full mask at a time.

[Step.lean](../Noel/Program/Step.lean) defines this operator directly for a query. [WP.lean](../Noel/Program/WP.lean) evaluates the two fixed points. [Parameterized rules](Fibered.md#wp-lifting) follow pointwise. The step case uses the same query postcondition on the residual main thread. A spawned expression receives `forkPost`. No caller continuation is transferred to a child. This is precisely where a naive duplication of a linear effect continuation would fail. [Program Logics à la Carte §6.1](https://maxv.dk/program_logics_a_la_carte.pdf#page=17) analyzes the analogous fork problem.

### Why this fixed point

For families write `X ≤ Y` for pointwise entailment. Define `ν F` as the pointwise join of all `X` with `X ≤ F X`. The external join is `OrderOps.join` applied to the set of possible components. The dual meet is `OrderOps.meet`. No family must be quoted as an internal formula. The resulting objects live in the same type `A` as other assertions.

Monotonicity follows because the recursive occurrences are all in positive positions, including the list fold. Although state ownership and the pure step appear on the left of wands, neither mentions the recursive family. `Φ` is a parameter. The monotonicity proof does not assume monotonicity of arbitrary client code in its argument.

For each post-fixed family `X`, inclusion into the join followed by monotonicity gives `X ≤ F(ν F)`. Taking the join gives `ν F ≤ F(ν F)`. Monotonicity makes `F(ν F)` itself post-fixed, yielding the converse. These are actual [Lean proofs](../Noel/Core/FixedPoint.lean). No continuity, contractiveness or limit lemma is used.

An infinite sequence of safe steps has no result obligation until a value is reached. A self-loop with no faulty alternative can therefore satisfy even a false postcondition. A stuck non-value cannot satisfy progress in an initialized, reachable configuration. This is partial correctness. The finite experiment in Section 2 exhibits the cost of replacing the greatest fixed point with the least one for this observation. The least fixed point used in Section 10 has an entirely different job inside a proof.

### Rule derivations

The core interface has a single command for each proof obligation. [Rules.lean](../Noel/Program/Rules.lean) gives exact types, including which parameters are implicit.

| Rule | Construction |
|---|---|
| `wp_value` and `wp_return` | Unfold once, use the value inverse and introduce a same-mask update for the return rule. Both are checked. |
| `fupd_wp` | Unfold once. At a value compose the updates. Otherwise frame the supplied state through the first update and compose with the opening update. |
| `wp_pure_step` | Establish reducibility by the supplied step. Use mask restriction and restoration. Uniqueness gives the unchanged state, target expression and empty fork list. Checked first for any successor family, then specialized to WP. |
| `wp_atomic`, `twp_atomic` | Frame the state through the initial mask change. Unfold the inner WP. Every main successor is a value, so its return update restores the original mask before the next scheduling boundary. Fork resources are preserved. |
| `wp_bind`, `twp_bind` | Prove the context simulation for both extrema. `lift_bind` applies these proofs at each input. |
| `wp_wand` and `twp_wand` | Specialize postcondition transport to a linear continuation. Checked for both fixed points. |
| `wp_frame` and `twp_frame` | Carry a resource through the main thread. The proof preserves the resources of all forked children. Both are checked. |
| `wp_cut`, `wp_focus` and `wp_seq_cut` | The cut uses `wp_wand` and the bind rule. Focusing also handles the frame's return certificate. |

An evaluation context `K` must preserve non-values, lift each step with the same state and children, and reflect **every** step of `K[e]` back to the hole when `e` is a non-value. Forward simulation alone permits a new failing branch in the context. The context law says nothing about `K[ofVal v]`. That expression is handled by the continuation. `HasSeq.ret` proves that sequencing a value really resumes the given continuation.

The first front end represents continuations by `Val → Expr`. Its values are independent of syntax. This makes the occurrence of `Expr` in the codomain strictly positive. An existing first-order syntax can supply particular context certificates and use `wp_cut` directly. It need not represent every Lean function as source syntax. Keep `HasSeq` out of the WP signature.

### One framing argument for both fixed points

The [transport lemma](../Noel/Core/FixedPoint.lean) takes a relation `K i j R` between two queries and a resource. Write `X ⇒ Y` when, for every such triple, `X i ∗ R ⊢ Y j`. If `F` is monotone and `X ⇒ Y` entails `F X ⇒ F Y`, both `ν F ⇒ ν F` and `μ F ⇒ μ F` follow. The proofs use an existential image and its right residual.

```text
image X j     = ∃ i R (h : K i j R), X i ∗ R
residual Y i  = ∀ j R (h : K i j R), R -∗ Y j
```

The order statements `image X ≤ Y` and `X ≤ residual Y` both express `X ⇒ Y`. For the greatest fixed point the image of `ν F` is post-fixed. For the least fixed point the residual of `μ F` is pre-fixed. These are the two short proofs in `FP.carriesGreatest` and `FP.carriesLeast`.

For [`PostFrame`](../Noel/Program/Rules.lean), the expression and mask stay fixed. The post changes from `P` to `Q` under `∀ v, P v ∗ R ⊢ Q v`. At a value, frame through the final update and apply this premise. At a step, carry `R` through both mask changes and reattach it to the main successor. The child list only needs pointwise inclusion, obtained by taking `R = emp`. This explains why no weakening or duplication is needed. The two [Carol tests](../Tests/Carol.lean) exercise the same application and framing script.

Consequently `Frame.core (wp w E e) = wp w E e` and `Frame.core (twp w E e) = twp w E e` are checked for every language, world and lawful native masked update. The refinement in Section 5 introduces no extra proof obligation in an application contract. These statements do not use bind, atomicity or adequacy.

### Lifting a primitive

For a new primitive prove a non-value fact and enumerate its physical outcomes. Under `S s` prove reducibility, obtain the primitive's ownership facts and use the appropriate local update for each branch. Rebuild `S s'` before returning the postcondition. For a value successor use `wp_return` and for a residual expression use the supplied continuation. Separate all child obligations explicitly. Package this lemma as a transparent precondition and a WP conclusion. The tactic for that primitive may reduce pure administrative steps and apply this theorem. The central transformer remains unchanged.

The design follows the state, mask and fork structure of [Iris from the Ground Up §§6–7](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf#page=43). The justification for recursion here is the order-theoretic proof above. Removing a symbol from an Iris definition while retaining its recursive proof principle would be unsound.

## 10. Recursion and linking

### Named specifications with a separate justification

Keep names in the module interface. Give them no special logical elimination rule. A group is an ordinary Lean function `d : I → Entry L A`, where `I` indexes both an implementation and all inputs needed for its specification. Each entry has a query and a precondition. For mutually recursive functions use a sum of their input types. Quantify over shared parameters such as a callback predicate or a location outside the group. The same implementation may have several specifications.

For instance, two mutually recursive entries for parity can be indexed by `Bool × Nat`. At `(b,n)` take `e = call (tag b) n` and precondition `P n`. Its postcondition demands the answer for parity `b` and returns the appropriate resource. The base cases must establish the right Boolean. The recursive calls switch tags. A single proof for the group permits both directions of recursion.

Write `F = stepWP w`. Collect the entries into a seed `S` and define a closure `C` in the proof of this group. The public rule is the following theorem in [Soundness.lean](../Noel/Canon/Soundness.lean).

```text
S(q) = ⋁ { pre(i) | query(i) = q }

for each i,  pre(i) ⊢ F(C)(query(i))
─────────────────────────────────────────────────────────────── wp_group
for each i,  pre(i) ⊢ WP(mask(i), expr(i), post(i))
```

Reading this rule from bottom to top explains where the use of Löb induction goes. For a value the premise is a real return obligation. For a non-value the premise exposes state, progress and **all physical successors**. Only in those successors does `C` occur. An entry step of a recursive call has to be provided by the source language. Rewriting the specification, opening an invariant or switching masks cannot create that step.

### Why the seed alone is insufficient

A simple tail call may return directly to a seed. A non-tail call returns to a continuation. A worker may compute for a few ordinary steps, use a proved library lemma or fork before making the next call. Coinducting with only the exact entry queries forces every implementation author to discover all of these residual configurations. Instead use the following closure once for the framework.

```text
B(Y)(E,t,Φ) =
  ∃ K e Q, ⌜IsCtx K ∧ t = K[e]⌝ ∧
           Y(E,e,Q) ∗ (∀ v, Q v -∗ Y(E,K[v],Φ))

G_S(Y)(q) = S(q) ∨ WP(q) ∨ U(q.mask,q.mask,Y(q)) ∨ B(Y)(q) ∨ F(Y)(q)
C         = μ Y. G_S(Y)
```

Every occurrence of `Y` is positive. The intermediate postcondition `Q` is an independently quantified argument and has no recursive parameter. The least closure lets a finite derivation combine hypotheses, proved specifications, updates, continuations and head reductions. The greatest fixed point in WP accounts for potentially infinite physical runs. The closure is proof infrastructure and has no effect on the meaning of a client assertion.

### Group soundness

[Canon.sound](../Noel/Canon/Soundness.lean) discharges the closure premise for `wp_group`. Here `∧` between families is pointwise additive conjunction, so both projections can be used to prove separate entailments from the same source.

1. Prove monotonicity of `G_S` and apply `FP.rollLeast`. Obtain `G_S(C) ≤ C`.
2. Assume `S ≤ F(C)`. Set `D = C ∧ F(C)`. Prove `G_S(D) ≤ D`. The `C` projection follows from `D ≤ C` and closure. For the other projection, handle the five alternatives separately.
3. For the seed use the assumption. For known WP unfold once and use `WP ≤ C`. For the step layer use `D ≤ C`. For the same-mask update use `D ≤ F(C)` and prove `U(E,E,F(C)(q)) ⊢ F(C)(q)` by cases on value recognition.
4. In the context layer, first consider a value at the hole. Project the head to `F(C)`, which returns `U(E,E,Q v)`. Frame in the single continuation, specialize it and project the result to `F(C)`. Absorb the update as in the previous case.
5. For a non-value at the hole, lift progress. Reflect each outer step and use the corresponding inner transition. Carry the continuation through both updates as a frame. The next main-thread obligation is assembled with `B(C) ≤ C` using the residual hole and the continuation projected to `C`. Preserve the children's obligations exactly. Do not duplicate the continuation.
6. Least-fixed-point induction yields `C ≤ D` and hence `C ≤ F(C)`. Greatest-fixed-point coinduction gives `C ≤ WP`. Since `WP ≤ C` by injection, the whole judgment collapses to WP. In particular `S ≤ WP`.

There is a useful converse. If `S ≤ WP`, unfolding WP and using monotonicity gives `S ≤ F(WP) ≤ F(C)`. Thus [`conservative`](../Noel/Canon/Soundness.lean) proves `C = WP ↔ S ≤ WP`. Taking `S` to be false gives the empty-hypothesis theorem. In particular we can read the judgment `H ; P ⊢ WP(e, Φ)` as `P ⊢ C_H(E,e,Φ)`. [The proof rules](../Noel/Canon/Hypotheses.lean) use this equality to share one continuation, update and frame argument across closed and open proofs. The ordinary case computes to WP so existing program rules still apply directly.

The [bind proofs](../Noel/Program/Rules.lean) work independently of Canon. For the greatest solution, coinduct on the union of completed WP and the family of computations placed under the fixed context. For the least solution, strengthen the induction family at the selected mask and postcondition with the contextual conclusion. The value case absorbs an update. The step case uses `IsCtx.lift` for progress and `IsCtx.reflect` for every outer step. Only the main residual carries the context. [The parameterized rule](../Noel/Program/Lifting.lean) instantiates both proofs pointwise.

The [compatibility criterion](ModularLibraries.md#when-a-new-recursive-rule-is-safe) gives a separate proof of closure soundness by composing four rule certificates.

### Checked non-tail boundary

[Non-tail recursion](../Examples/HeapLang/Recursion.lean) uses the natural-number input as the group index. At zero, `countdown` returns zero. At a successor it calls itself on the predecessor and adds one to the result. Its precondition is an arbitrary resource `R`. The postcondition combines the result equality with `R`. The uniform proof `nonTailBody` takes cases on the input. It calls `wp_apply IH using [HR] as v ⟨%hv,HR⟩` and uses `wp_ret` in the continuation. The final theorem `nonTail` discharges the group with `recursive_spec` and the physical step from the linked code table.

### Using the rule in a library

At a recursive entry, unfold only the code at the selected tag. Prove a physical step into its body, or enumerate all branches if the step is nondeterministic. The resulting goal uses `C`. The injection `S ≤ C` is the induction hypothesis for each group entry, with precisely its precondition and postcondition. A proved external contract enters through `WP ≤ C`. A recursive use under a continuation enters through `B(C) ≤ C`. Framing follows by choosing the identity context and a transformed value postcondition. Finish each terminal path with the value clause. The exported theorem only mentions WP.

Three patterns cover common uses of Löb induction.

| Earlier proof pattern | Here |
|---|---|
| Recursive call and loop invariant | A seed over arguments and resources that vary across iterations |
| Mutual recursion or retry after a failed CAS | A group of entries, with the failure edge justified by a real step |
| Recursive ownership or data relation | Ordinary induction on finite data or an external monotone fixed point on the semantic predicate family, with a separate representation if stored |

There is deliberately no replacement for arbitrary negative recursive equations. A proof needing such an equation must exhibit a positive code and an independent realization theorem, or it lies outside this design. Coinduction by itself only justifies positive operators. It cannot turn a self-referential promise about storage into a semantic contract.

### Module assembly

Make each library theorem parametric in the completed physical environment. A provider proves facts about its own code entries. The client uses only exported entailments at that environment. [Calls.lean](../Examples/HeapLang/Calls.lean) demonstrates the boundary with the generic `twice` client, `identity` and `linked`. The final theorem has a physical code equation and no callback assumption. There is no step that searches the code table for a logical theorem.

For several libraries, form the dependency graph of the exported specifications. Discharge acyclic dependencies by ordinary theorem application. Prove each strongly connected component with `wp_group`. A dependency on an unproved member of the same component must be expressed through the local closure after progress. A pair of Lean theorems parameterized by one another is insufficient. An external combinator that requires the ordinary WP of the very function being proved needs special care. The local seed is not that WP. For a reusable higher-order combinator, export a [uniform theorem](Modularity.md#recursive-callbacks-through-a-separate-map-library) once. The recursive client can then instantiate both its callback and its conclusion under the same hypotheses without importing its implementation. There is no automatic conversion from the local closure to a callback contract before group soundness. Export a boxed specification only after proving that all captured assumptions can be reused. One-shot specifications stay wands.


## 11. Adequacy

### What a closed result says

[Adequacy.lean](../Noel/Program/Adequacy.lean) defines pool steps by choosing a list prefix, the active thread and a suffix. Replace the active thread with its successor, keep the other positions unchanged and append all spawned expressions in order. A value stays in the pool. Position zero always denotes the main thread. `Reach` is the finite reflexive and transitive closure, with the physical state threaded through it.

For any ordinary predicate `φ : Val → Prop`, the initialization premise is

```text
∃ r : Good R, (pool(⊤ₘ) ∗ S(s₀) ∗ WP(⊤ₘ,e,λv. ⌜φ v⌝))(r)
```

The statement fixes the exact masked update instance `S_store.updates`, where `S_store` is the selected storage provider and `S` is the language state interpretation. The proof must establish two facts for every state and pool reachable from `([e],s₀)`.

* Each thread is a value or can step in that state.
* Whenever the first thread is a value `v`, `φ v` holds, even if child threads are still running.

The safety statement has no fairness assumption, termination conclusion or guarantee of a returned resource after the scheduler stops. The theorem also gives no conclusion about a state whose logical interpretation cannot be initialized. A vacuous state predicate is therefore useless for verification. The initialization lemma of each concrete language must build a valid resource and distribute the physical authority, exclusive permissions, enabled mask, empty table and any client ghost data.

### Safety proof

Maintain a valid resource carrying one full pool assertion, one current state interpretation, one main WP and the separating conjunction of all remaining WPs at `forkPost`. Induct on the finite reachability derivation. The basis is initialization with an empty list of children. The induction variable is an ordinary physical execution prefix external to assertions.

To simulate any scheduler choice, isolate the selected WP. The non-value premise follows from the scheduled step. Feed it the state and run the first masked update using the rest of the thread resources as the preserved frame. Select exactly the scheduled transition under the universal quantifier. Run the second update with the same untouched threads as frame. Extract a valid resource supporting the new state, residual WP and the child list. Reassociate according to the physical pool order and reestablish the invariant.

To observe progress of any non-value, start again from the invariant at that reachable state. Perform just the first update and extract the pure reducibility witness. To observe a main return, use `wp_value`, run its same-mask update and extract the pure result. These observations use independent existential witnesses in the metatheory. They do not copy the state assertion inside a program proof.

### A concrete closed test

[Calls.lean](../Examples/HeapLang/Calls.lean) uses the standard [HeapLang initial pool](../Noel/HeapLang/Adequacy.lean) with any finite heap. The client calls an identity closure twice and returns its input. `Calls.safeCalls` needs only a code equation and physical parameters. `Calls.totalIdentity` establishes [strong termination](Roadmap.md#strong-total-correctness) of one resolved call.

### Trust boundary

The proof of the simulation only needs the concrete definition of updates and correct resource laws. The provider's `Store.Valid` evidence is consumed when deriving the library operations that produce WPs. A language that uses those operations must also construct such a provider. An abstract assertion type with abstract masked updates alone cannot turn an arbitrary internal proposition into a Lean fact. This is why the initialization premise of adequacy includes a real satisfying resource.

### Port to HOL

[The HOL exploration](HOL.md) describes a direct port to ordinary HOL, with HOL4 as the first test system. Fix simple carrier types and pass resource operations as data. Represent the valid resources of a varying algebra by a predicate on the fixed carrier. Canonical assertions are upward closed and false on invalid resources. Restrict joins and meets to admissible families and use one query type for each language instance. These obligations keep the fixed points in the intended fiber.

For countably branching instances, codes can use well-founded labelled trees with children indexed by naturals. For a more general fixed instance pick a simple type of positions that covers its operation arities. Restrict the active positions at each node. Instantiate the carrier on this type of trees only after defining it. HOL choice suffices for `codeOf`. The proof of `Storable.exact_iff` uses the valid unit, not dependent elimination.


## 12. Implementation order

### Repository map

Each row links to the defining module. For a shorter route from a specification or a tactic to its implementation, use the [Carol index](Carol.md#where-to-find-a-definition). [Examples](../Examples) contains the language instances, clients and linkers. [Tests](../Tests) checks the proof state, rejected calls, proof dependencies and executions.

| Module | Responsibility | Key results or operations |
|---|---|---|
| [Core/Resource](../Noel/Core/Resource.lean) | Resource algebra, validity and extension | Increasing assertions on valid resources |
| [Core/BI/Base](../Noel/Core/BI/Base.lean) | Complete order and shared Jingle BI laws | Independent of the resource model |
| [Core/BI](../Noel/Core/BI.lean) | Resource interpretation | Persistence and basic updates |
| [Core/Fiber](../Noel/Core/Fiber.lean) | Context-indexed assertions | Pointwise BI, substitution and adjoints |
| [Core/Update](../Noel/Core/Update.lean) | World updates | Pool change and substitution |
| [Core/Mask](../Noel/Core/Mask.lean) | Masked updates | Reservation and same-mask introduction |
| [Core/FixedPoint](../Noel/Core/FixedPoint.lean) | Least and greatest solutions | Unfolding and [change of parameters](Fibered.md#indexed-fixed-points) |
| [Core/Frame](../Noel/Core/Frame.lean) | Predicate transformers | Largest frame-preserving refinement and substitution |
| [Ghost/Bank](../Noel/Ghost/Bank.lean) | Typed names, banks and `SubG` | Algebra embeddings independent of storage |
| [Ghost/Signature](../Noel/Ghost/Signature.lean) | Role selection and recursive arguments | `InG.read` connects the resource and operation selected by one path |
| [Ghost/Naming](../Noel/Ghost/Naming.lean) | Abstract client view of names | Agreement on semantic assertions |
| [Ghost/Transport](../Noel/Ghost/Transport.lean) | Change of resource carrier | Adjunction, separation and [one-way update](FiberAndLibraries.md#one-change-of-carrier-that-works) |
| [Ghost/Ownership](../Noel/Ghost/Ownership.lean) | Named ownership for every arity | Splitting, allocation, agreement and local updates |
| [Ghost/Heap/Map](../Noel/Ghost/Heap/Map.lean) | Finite maps | Fresh addresses and local updates, with no logical dependencies |
| [Ghost/Heap](../Noel/Ghost/Heap.lean) | Finite maps and fractional ownership | Agreement and frame-preserving allocation, replacement and release |
| [Ghost/Agreement](../Noel/Ghost/Agreement.lean) | Publishing a value under a fresh name | Uniqueness of a published value |
| [Vault/Formula](../Noel/Vault/Formula.lean) | Stored formula grammar | No semantic carrier parameter |
| [Vault/Representation](../Noel/Vault/Representation.lean) | Denotation and representation evidence | Exact representation is storage at empty support |
| [Vault/Storage](../Noel/Vault/Storage.lean) | Storage under an initial assertion | Compose conversions, choose codes for a family and pack the initial body |
| [Vault/Resource](../Noel/Vault/Resource.lean) | Invariant resource carrier | Validity and initial pool split |
| [Vault/Update](../Noel/Vault/Update.lean) | Concrete masked updates | Allocation, opening and closing |
| [Vault/Invariant](../Noel/Vault/Invariant.lean) | Public invariant rules | Semantic body, linear close, canonical updates |
| [Program/Language](../Noel/Program/Language.lean) | Language and physical step interface | Values, threads and evaluation contexts |
| [Program/Context](../Noel/Program/Context.lean) | Evaluation frames | Composition and descent through certified positions |
| [Program/Step](../Noel/Program/Step.lean) | Open physical step operator | Monotonicity and postcondition framing |
| [Program/WP](../Noel/Program/WP.lean) | WP and TWP | One step operator with two fixed points |
| [Program/Rules](../Noel/Program/Rules.lean) | Derived program rules | Bind, updates, atomicity and fork |
| [Program/Lifting](../Noel/Program/Lifting.lean) | Derived rules for varying inputs | Value, frame, bind and substitution for WP and TWP |
| [Program/Invariant](../Noel/Program/Invariant.lean) | Atomic invariant access | Close the row during the same step |
| [Program/Adequacy](../Noel/Program/Adequacy.lean) | Thread pools | Safety and strong termination |
| [Program/Progress](../Noel/Program/Progress.lean) | Labelled steps | Erasure and conditional fair response |
| [Canon/Closure](../Noel/Canon/Closure.lean) | Named entries and least closure | Seed, cuts and progress |
| [Canon/Compatibility](../Noel/Canon/Compatibility.lean) | Criterion for combining recursive rules | Composition and soundness of compatible rules |
| [Canon/Soundness](../Noel/Canon/Soundness.lean) | Productivity of the concrete closure | Export checked groups as completed WP |
| [Canon/Hypotheses](../Noel/Canon/Hypotheses.lean) | Judgments under pending specifications | Shared rules for closed and open proofs |
| [Carol/Logic](../Noel/Carol/Logic.lean) | Local specification environment | World, assumptions, language types and implicit choices |
| [Carol/Notation](../Noel/Carol/Notation.lean) | Surface grammar | WP, TWP, triples, masks, connectives and `closed` |
| [Carol/Application](../Noel/Carol/Application.lean) | Program expressions | Language-specific calls and nested evaluation |
| [Carol/Display](../Noel/Carol/Display.lean) | Proof-state printer | Reconstruct client syntax in the current environment |
| [Carol/Updates](../Noel/Carol/Updates.lean) | Updates in program proofs | Same-mask elimination and atomic access in both modes |
| [Carol/Storage](../Noel/Carol/Storage.lean) | Storage inference, persistence and `iinv` | Rules for stored assertions |
| [Carol/Focus](../Noel/Carol/Focus.lean) | Evaluation-position search | Try certified subcomputations from the inside out |
| [Carol/Tactics](../Noel/Carol/Tactics.lean) | Client commands | `wp_apply`, `wp_ret` and `wp_closed` |
| [Carol/Recursion](../Noel/Carol/Recursion.lean) | Recursive proof interface | `recursive_spec` for groups and `loop_spec` for one entry |
| [HeapLang](../Noel/HeapLang.lean) | Complete language interface | One import for programs, contracts, proof mode and adequacy |
| [HeapLang/Syntax](../Noel/HeapLang/Syntax.lean) | Tagged values, closures and expressions | Executable structural equality on captured values and trees |
| [HeapLang/Semantics](../Noel/HeapLang/Semantics.lean) | Call-by-value transitions | Atomicity, frames, fork and physical call entry |
| [HeapLang/Model](../Noel/HeapLang/Model.lean) | A heap bank and state interpretation | A returned address carries ordinary storable ownership |
| [HeapLang/Notation](../Noel/HeapLang/Notation.lean) | Scoped points-to notation and calls | Full and fractional ownership at one assertion type |
| [HeapLang/PrimitiveLaws](../Noel/HeapLang/PrimitiveLaws.lean) | Instruction rules | Every fresh allocation choice, shared reads, CAS, writes and release |
| [HeapLang/Adequacy](../Noel/HeapLang/Adequacy.lean) | Initialize the concrete pool | Safety and strong termination from any finite heap |
| [HeapLang/Tactics](../Noel/HeapLang/Tactics.lean) | Heap proof commands | Certified focus with named spatial inputs |
| [Program/Atomic](../Noel/Program/Atomic.lean) | Logically atomic triples and updates | Coinduction, abort, commit and sequential use |
| [Carol/Atomic](../Noel/Carol/Atomic.lean) | Use an operation under a client invariant | Restore private resources on retry and allow ghost changes on commit |
| [HeapLang/Modify](../Noel/HeapLang/Modify.lean) | Read, compute and retry CAS | One abstract state change across any number of physical attempts |

### Sequence of work

1. **Keep the foundation checked.** The axiom audit covers the store, the two bind proofs, recursive closure and both adequacy theorems.
2. **Select resources by role.** The [lock](../Examples/HeapLang/Lock.lean), [counter](../Examples/HeapLang/Atomic/Counter.lean) and [job slot](Once.md) share a language and use distinct layouts built from [named banks](ModularLibraries.md#selecting-a-named-resource).
3. **Prove a library contract once.** A [program environment](ModularLibraries.md#uniform-partial-correctness) supplies the same assumptions to callback premises and the conclusion. The [map](../Examples/Map/Client.lean) and [mutually recursive job](../Examples/HeapLang/Once/Client.lean) discharge physical entry steps at their recursive boundaries.
4. **Assemble stored protocols.** One [signature](ModularLibraries.md#extensible-ownership-of-formulas) supports the [reordered assembly](../Tests/Modularity/Reorder.lean), the [directory](../Examples/Directory/Link.lean) and the [concurrent slot](../Examples/HeapLang/Once.lean).
5. **Use a finite heap.** [HeapLang](HeapLang.md) gives closures, allocation, load, store, free, CAS and fork a shared operational semantics. The [linked heap client](../Examples/HeapLang/Linked.lean) combines recursive tree copy, a spin lock, Landin’s knot and a reentrant job slot. The generic `twp_primitive` covers both deterministic instructions and all fresh choices of a dynamic allocation.
6. **Specify a retrying operation.** The [verified CAS loop](LogicalAtomicity.md) exports logically atomic triples. The counter and stack clients share a commit rule and keep their own representation invariants.

The proof-mode slice stays usable during these steps. Each tactic enhancement should remove a concrete burden from an existing client. Completing a large interactive tactic language is not a prerequisite for evaluating the logic.

## 13. Acceptance tests

The build checks that every target elaborates. The following cases test the claims about the logic and its user interface.

| Claim | Positive case | Negative or limiting case |
|---|---|---|
| First-class contracts | Apply the same unknown callback twice and retain an unrelated frame | Reuse the consumed input or a one-shot contract |
| Open linking | Verify the same client against two implementations of its premise | Remove the entry and obtain a stuck physical call |
| Actual progress | Verify a self-loop with any partial postcondition | Add a wrong-result alternative or a fault branch |
| Context soundness | Focus a non-tail recursive call | A context with an extra failing transition lacks reflection |
| Higher-order storage | Load a persistent descriptor, close the invariant and call it | A bare arbitrary WP receives no automatic representation |
| Recursive group | Prove mutually recursive parity and a non-tail recursive function | A pair of declarations with no body proof cannot be linked |
| Shared mutable data | Allocate a lock over a representable predicate and transfer its contents | Attempt a second opening or use an unreturned linear body |
| Concurrency | Fork two workers with disjoint resources, then a CAS counter | Give one full cell to both workers or ignore a stuck child |
| Adequacy | Initialize and prove safety from an actual physical heap | An unsatisfiable initial state cannot launch a verification |

### Comparison with Iris

The target is similar day-to-day ergonomics for higher-order calls, framing, invariants and concurrent program proofs. The [four modularity experiments](Modularity.md) exercise these interfaces in two small languages. Equal expressiveness or equal proof effort has not been established.

| Iris capability | Treatment in this design |
|---|---|
| First-class language-generic WP, quantification over postconditions | Present in the checked generic definition |
| Framing, masks, atomic access and forks | Checked in Lean and used in closed programs |
| Löb for recursive program specifications | Replaced by external coinduction with physical progress |
| Saved propositions and higher-order state | Exact naming and resource-dependent storage share one judgment. Unrestricted semantic quotation remains unavailable. |
| Negative recursive predicates, later credits and rules depending on contractiveness | No general counterpart |
| Total correctness, liveness, weak memory and fairness | [One framework, separate execution guarantees](Roadmap.md). TWP and a fair response lemma are implemented. |

For a serious comparison port one higher-order library and one concurrent algorithm with the same public preconditions on both sides. Record changes to client signatures, representation obligations at library boundaries, explicit frame and mask manipulations, and proofs needed only for linking. Count provider work separately from client work. A change from an arbitrary assertion parameter to a representable one is an observable loss even if the client proof has the same number of lines.

## 14. Reproduction

Install Lean through [elan](https://github.com/leanprover/elan) and install Git. The repository pins Lean 4.34.1 and the [Jingle](https://github.com/Wybxc/Jingle) package. The manifest fixes the transitive revisions. The first build needs network access to fetch the toolchain and packages.

```sh
git clone https://github.com/Wybxc/Noel.git
cd Noel
lake build
lake test
```

Run `lake env lean Noel/HeapLang/Semantics.lean` to check the concrete client. [Proof status](ProofStatus.md#reproduce-the-audit) explains how CI replays declarations and audits their axioms. The [finite WP](../Tests/Decision.lean) and [progress](../Tests/Progress.lean) experiments run with the Lean tests.

To inspect progress interactively, open `Examples/Twice.lean` and place the cursor after `wp_apply`. The consumed spatial input should be absent and the new value binder should be a Lean local. In `Tests/Carol.lean` the failure checks use Lean's `fail_if_success`. Removing that wrapper from a negative example reveals the current diagnostic.


## 15. Source map

### Rattle implementation

These links pin [the inspected Rattle revision](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle). The right column records decisions in this project. Each is a design inference from the implementation.

| Rattle source | Consequence here |
|---|---|
| [Logic README, limits on closure contracts and triples](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/README.md#L175-L197) | Rattle describes derivational triples that cannot be nested in assertions. Preserve first-class semantic WP as a non-negotiable client requirement. |
| [Assertions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/assertions/src/Assertion.antt#L18) and [ghost resources](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/assertions/src/Ghost.antt) | Separate increasing assertions, splitting and updates from the resources chosen by a particular language. The Lean model uses a smaller commutative interface. |
| [Formula constructors](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/ownership/src/Formula.antt#L50) and [meaning of stored specifications](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/ownership/src/Stored/Meaning.antt#L94-L160) | The stored `fspec` case refers to a declaration predicate. Ownership definitions also use finite-depth witnesses. Keep a distinction between representation and meaning while proving client-facing contracts separately. |
| [Layered world](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/third_party/nola/logic/ownership/src/Stored/World.antt), [borrows](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/third_party/nola/logic/types/src/Stored/Borrows.antt) and [invariants](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/types/src/Stored/Invariants.antt) | Fix dependencies before defining world satisfaction. The current language has one invariant table. It makes no claim to Rattle's borrow, lifetime or weak-memory support. |
| [Leads](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/triples/src/Leading.antt#L45-L75) and [triple interface](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/triples/src/Triple.antt) | Identify loop and call reasoning separately from an unrestricted logical induction principle. Here one group theorem handles recursion. |
| [Thread adequacy](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/sep/src/Adequate/Thread.antt#L431-L470) and [call interpreter equations](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/sep/src/Proofs/Solution.antt#L4) | Rattle distinguishes inlining, jumping and measures. The call interpreter accounts for a step before the callee. This design uses physical entry steps and starts with partial correctness. |
| [Named hypothesis removal](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/specs/src/Proofs/SepScript.antt#L57-L96) and [separation scripts](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/sep/src/Script.antt) | Taking selected hypotheses needs a proof of a resource split. Use Jingle's existing context operations for the same obligation. |
| [Cell clients](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/contracts/tests/src/Memory/Cells/AppCode.antt) and [hard cases](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/contracts/tests/src/HardParts.antt) | Evaluate interface quality with actual calls and shared state. [The linked program](../Examples/HeapLang/Linked.lean) exercises both with closures, recursive calls and dynamically allocated addresses. |

### Papers and mechanizations

* [Foo, Nguyen and Chin, *Iris on Indirection Theory*](https://arxiv.org/pdf/2610.41202). Sections 3 and 5 motivate the [ghost cell experiment](#extensible-ghost-cells). The approximation model and its guarded WP remain outside Noel.
* [Li, Doenges and Azevedo de Amorim, *Fibered Separation Logic*](https://arxiv.org/pdf/2611.08685). Sections 3–6 motivate the pointwise model, contextual substitution and the frame-preserving core.
* [Matsushita and Tsukada, *Nola: Later-Free Ghost State for Verifying Termination in Iris*](https://shiatsumat.github.io/papers/pldi2025-nola.pdf). Read §§1, 3, 4 and 6 for paradoxes, formula interpretation, derivability and the boundaries of storage. This project's safety WP has a different correctness target.
* [Jung et al., *Iris from the Ground Up*](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf). The state interpretation, masks, separating implication and fork obligations provide the reference interface. The new fixed-point proof must stand on its own.
* [*Program Logics à la Carte*](https://maxv.dk/program_logics_a_la_carte.pdf). Read §§3–4 for modular effect reasoning and §6.1 for linear continuations in concurrency. We use the continuation discipline without assuming that handler modularity is required for an open WP.
* [Ni and Shao, *Certified Assembly Programming with Embedded Code Pointers*](https://flint.cs.yale.edu/flint/publications/xcap.pdf). Its code-pointer problem is a useful test for the distinction between a first-class behavioral assumption and a library's obligation to establish that behavior.
* [Krebbers et al., *MoSeL*](https://iris-project.org/pdfs/2018-icfp-mosel-final.pdf) and [*Iris in Lean*](https://arxiv.org/pdf/2609.24252). These inform the decision to reuse a logic-parametric proof mode. [The manifest](../lake-manifest.json) pins Jingle and its dependencies.
* [Rothgang, Rabe and Benzmüller, *Dependently Typed Higher-Order Logic*](https://doi.org/10.1145/3771725). The [translation via partial equivalence relations](https://arxiv.org/pdf/2305.15382#page=8) informs our [HOL transfer plan](HOL.md).
* [Lean reference on propositions and quantifiers](https://lean-lang.org/doc/reference/latest/Basic-Propositions/Quantifiers/). Distinguish an entailment in `Prop` from an element of the assertion type and from a computational witness such as `Rep`.
