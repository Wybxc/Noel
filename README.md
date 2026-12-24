# Noel

[![Lean](https://github.com/Wybxc/Noel/actions/workflows/ci.yml/badge.svg)](https://github.com/Wybxc/Noel/actions/workflows/ci.yml)

Noel is a **later-free separation logic in Lean 4** for higher-order concurrent programs. You can specify a callback, store its contract behind a lock, and prove that two threads racing to run a job cannot both take its input. [Carol](docs/Carol.md) adds program verification commands to [Jingle](https://github.com/Wybxc/Jingle), an independent BI proof mode for Lean.

[**Noel from the Ground Up**](docs/ground-up/noel-from-the-ground-up.pdf) develops the logic through two examples, a shared bit and a recursive tree copier. The two arguments come together in a race for a job that can call its own worker back. The [article sources and reading guide](docs/ground-up/) include an index from the mathematical arguments to the Lean declarations.

[Write a specification](docs/Carol.md) · [Verify heap programs](docs/HeapLang.md) · [Compare with Iris](docs/Interface.md) · [Explore the concurrent job slot](docs/Once.md) · [Read the design](docs/Design.md)

Lean checks the [safety and strong termination theorems](Noel/Program/Adequacy.lean) for an open, language-independent WP and TWP. [CI](.github/workflows/ci.yml) replays the compiled declarations and [checks their transitive axioms](docs/ProofStatus.md#reproduce-the-audit) across the library, examples and tests.

## A contract you can use twice

Suppose `f` consumes `P x` and, if it returns `y`, gives back `P y`. Each Hoare triple is reusable. Both calls must still supply their own input. The proof below keeps a separate resource `R` throughout.

```lean
import Noel

open Noel.Carol Noel.Carol.Local

variable [c : Logic]

abbrev Preserves (f : Val → Expr) (P : Val → Assertion) : Assertion :=
  ∀ x, { P x } (f x) { y => P y }

theorem twice_frame [c.lang.HasSeq] (f : Val → Expr) (P : Val → Assertion)
    (x : Val) (R : Assertion) :
    Preserves f P ∗ P x ∗ R ⊢ WP (f (f x)) { r => P r ∗ R } := by
  iintro ⟨#Hf, Hx, HR⟩
  wp_apply Hf using [Hx] as y Hy
  wp_apply Hf using [Hy] as r Hr
  iframe
```

The `#` in `#Hf` keeps the entire family of triples available for both calls. The first `wp_apply` finds the inner call in `f (f x)`. It consumes `Hx` and names the result `y`. [Carol shows](Tests/Display.lean) the remaining resources and goal.

```text
□Hf : ∀ x, { P x } (f x) { y => P y }
∗HR : R
∗Hy : P y
⊢ WP (f y) { r => P r ∗ R }
```

The second call uses `Hy`. Then `iframe` combines its result with `HR`. The language supplies sequencing through `HasSeq`. In a program position, `f (f x)` therefore means `seq (f x) f`. [An execution test](Tests/Execution.lean) checks the same two calls with a concrete successor function.

With `[c : Logic]` the same definition works across languages. For a particular world `w`, use [`variable [LogicFor w]`](docs/Carol.md#supplying-the-environment) in a Lean section. Ordinary definitions and theorems then share the caller’s assumptions. A [recursive client](Examples/Map/Client.lean) writes `map_spec Expr.copy id R xs`. Use `closed w => …` when the result requires completed WP.

| What to express | Safety | Strong termination |
|---|---|---|
| Contract | `{ P } e { v => Q v }` | `TOTAL { P } e { v => Q v }` |
| Contract with a mask | `{ P } e @ E { v => Q v }` | `TOTAL { P } e @ E { v => Q v }` |
| Goal | `WP e { v => Q v }` | `TWP e { v => Q v }` |
| Goal with a mask | `WP e @ E { v => Q v }` | `TWP e @ E { v => Q v }` |

Omit `@ E` for the full mask `⊤`. Use `{ R }` when the result is irrelevant. [Writing specifications with Carol](docs/Carol.md) includes a callback returned by another program.

Ordinary triples include a box around the whole contract. For a one-shot callback that captures a resource, write `P -∗ WP e { v => Q v }`. A [logically atomic contract](docs/LogicalAtomicity.md) is also an assertion. For example, the [counter interface](Examples/HeapLang/Atomic/Interface.lean) exposes the old value only at the atomic step.

```lean
ATOMIC ⟨ n => value a n ⟩ (inc a) @ D ⟨ value a (n+1) | .nat (n+1) ⟩
```

The mask `D` reserves permissions for the implementation. The client can use the complementary permissions at the atomic step. A library exports a proved contract with `⊢ ATOMIC …`.

## How Noel handles recursion and storage

An assertion `P` has the same type in a triple, an invariant and an ownership claim. The proof obligations depend on what you do with it.

| Operation | What the proof establishes | Example |
|---|---|---|
| Compose resources | A single `InG` selects the bank for `own γ x` or `own γ op Φ`. Updates preserve compatible frames. | [A counter carrying an assertion](Tests/Ownership.lean) |
| Store an assertion | Installing `inv N P` chooses a way to recover `P`. Opening returns `P` and the obligation to restore it. A shared name `saved γ P` records agreement on `P`. | [A lock protecting a callback](Examples/HeapLang/Lock.lean) |
| Prove recursive calls | A library can use callbacks under the caller's assumptions. Closing a recursive proof requires actual program steps. | [Tree traversal through a closure](Examples/HeapLang/Map/Client.lean) |

Two forms of circularity get separate proofs. [Vault](Noel/Vault/Invariant.lean) explains how resources can refer to assertions. [Canon](Noel/Canon/Soundness.lean) explains when a cyclic proof yields a closed WP. Neither proof requires a later modality in the contract.

## Run the project

Install [elan](https://github.com/leanprover/elan) and Git. The repository pins Lean 4.34.1 and a [Jingle](https://github.com/Wybxc/Jingle) commit. The first build downloads the dependencies.

```sh
git clone https://github.com/Wybxc/Noel.git
cd Noel
lake build
lake test
```

`lake build` builds the library. `lake test` checks the examples, expected failures and proof-state snapshots. It also runs [seven program experiments](Tests/Execution/Programs.lean), compares [finite WP with reachability](Tests/Decision.lean) and tests [scheduling and memory visibility](Tests/Progress.lean). These finite checks complement the general proofs.

See [Proof status](docs/ProofStatus.md#reproduce-the-audit) for the CI commands and instructions for inspecting a single theorem.

## Examples

| Program | Property to look for |
|---|---|
| [Dynamic references](Examples/HeapLang/Cells.lean) | Allocate two cells and frame a write, or fork readers with half a share each. Both programs terminate on every schedule. |
| [Logically atomic operations](docs/LogicalAtomicity.md) | Verify one CAS loop, then use its abstract contracts to reason about two concurrent increments and a stack. |
| [Four libraries, one heap](Examples/HeapLang/Linked.lean) | Compose a spin lock protecting a recursive map, a self-referential closure and a race for one reentrant job. [Read the linked proof](docs/HeapLang.md#four-libraries-on-one-heap). |
| [Call a closure twice](Examples/HeapLang/Calls.lean) | The generic callback client links to an identity closure. Its entry step also gives a total call rule. |
| [Non-tail recursion](Examples/HeapLang/Recursion.lean) | The caller uses a recursive result in its continuation. |
| [Shared spin lock](Examples/HeapLang/Lock.lean) | Two threads share a lock protecting a linear resource and a callback. |
| [Landin’s knot](Examples/HeapLang/Landin.lean) | A closure captures the address where it is stored and calls through that address. |
| [Concurrent counter](Examples/HeapLang/Atomic/Counter.lean) | A ghost map tracks the two workers. The parent returns 1 or 2 without a join. |
| [Concurrent stack](Examples/HeapLang/Atomic/Stack.lean) | A push races a pop. Even a unit payload is distinguishable from an empty stack. |
| [Callback directory](Examples/Directory/Link.lean) | Agreement identifies a hidden precondition before a recursive call. |
| [One-shot job slot](Examples/HeapLang/Once.lean) | A callback may re-enter the slot. Only a successful claim transfers its input. |

## Scope

`WP` permits divergence. It checks every reachable thread for safety and constrains the main thread's result if it returns. `TWP` also requires termination of the entire pool. [Conditional response](Noel/Program/Progress.lean) has explicit scheduling and progress premises. General liveness and weak memory are on the [roadmap](docs/Roadmap.md).

The logic supports higher-order storage with [representation conditions](docs/Design.md#exactly-what-can-be-stored). A boxed callback can accompany a linear payload in an invariant. [Replacing the callback](docs/Interface.md#replacing-a-stored-callback) still requires returning the payload. Publishing an arbitrary WP under a fresh agreement name requires stronger evidence. [The comparison with Iris](docs/Interface.md) explains these limits and the absence of a general Löb rule.

## Implementation guide

| Module | Role |
|---|---|
| [Core](Noel/Core) | The resource model, [shared BI laws](docs/Design.md#shared-bi-and-imports), predicate families, updates, fixed points and framing |
| [Ghost](Noel/Ghost) | Named ownership, [finite heaps](Noel/Ghost/Heap.lean), transport and saved predicates |
| [Vault](Noel/Vault) | Interpreted storage, the invariant table and assertion-level access |
| [Program](Noel/Program) | The language interface, open WP, rules and concurrent adequacy |
| [HeapLang](Noel/HeapLang) | [Dynamic references](docs/HeapLang.md), first-class closures, concurrent execution and proof commands |
| [Canon](Noel/Canon) | Named recursive specifications justified by actual steps and an external closure |
| [Carol](Noel/Carol) | [Notation, printing and proof tactics](docs/Carol.md#where-to-find-a-definition) built on [Jingle](https://github.com/Wybxc/Jingle) |

The [module index](docs/Design.md#repository-map) links definitions to their files. [Modular libraries](docs/ModularLibraries.md) follows the path from a client to a linked proof. [Fiber](docs/Fibered.md) covers parameterized reasoning and [transport](docs/FiberAndLibraries.md) across resource models. The [design decisions](docs/DesignAndEffort.md) and [HOL study](docs/HOL.md) describe the research questions.

## Sources and influences

Noel grew out of an effort to reimplement [Rattle's program logic](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/README.md) in Lean. We wanted to use its approach to [invariants](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/types/src/Stored/Invariants.antt#L107-L123) and [procedure contracts](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/contracts/src/Crate.antt#L123-L140) across languages, with Hoare triples that are themselves assertions. This led to [supported representations](docs/ground-up/04-representation.typ) for invariant bodies and [open weakest preconditions](docs/ground-up/08-callbacks.typ) for recursive callbacks.

* [Iris](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf) is our reference for expressing weakest preconditions and triples as assertions, and for masks, invariants and fork obligations.
* [Nola](https://shiatsumat.github.io/papers/pldi2025-nola.pdf) develops later-free ghost state within Iris. [Rattle adopts its use of formulas](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/RELATED_WORK.md#L98-L107) for borrows and invariants in a program logic of its own, formalized in AnTT.
* [Jingle](https://github.com/Wybxc/Jingle) provides the BI operations, generic proofs and proof mode. Noel supplies the resource model and program logic. Carol adds program-specific rules and syntax.
* [Iris-Lean](https://github.com/leanprover-community/iris-lean/tree/04b7689c294bb1dd6401e2dd53b337871934ea47/Iris) is the source of the original Lean proof engine adapted by Jingle. [Iris in Lean](https://arxiv.org/abs/2609.24252) and [MoSeL](https://iris-project.org/pdfs/2018-icfp-mosel-final.pdf) inform the reuse of its proof mode.
* [Program Logics à la Carte](https://maxv.dk/program_logics_a_la_carte.pdf) informs linear continuations. [XCAP](https://flint.cs.yale.edu/flint/publications/xcap.pdf) motivates the code-pointer example.
* [Fibered Separation Logic](https://arxiv.org/abs/2611.08685) motivates indexed predicates and a universal property for framing.
* [Iris on Indirection Theory](https://arxiv.org/abs/2610.41202) motivates the [experiment with represented ghost cells](docs/Design.md#extensible-ghost-cells).
* [Dependently Typed Higher-Order Logic](https://doi.org/10.1145/3771725) informs the [HOL exploration](docs/HOL.md) and how Vault retains witnesses through equality.
* [Lilo](https://iris-project.org/pdfs/2025-oopsla-lilo.pdf) and [Cosmo](https://iris-project.org/pdfs/2020-icfp-cosmo-final.pdf) inform our longer-term goals for liveness and weak memory.

The [source map](docs/Design.md#15-source-map) links individual implementation decisions to their sources.

## License

Noel is licensed under the [Apache License, Version 2.0](LICENSE). Dependencies retain their own licenses.
