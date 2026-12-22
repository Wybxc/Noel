# Noel

Noel is a Lean separation logic for verifying higher-order concurrent programs without a later modality in client proofs. Its [open small-step semantics](Noel/Program/WP.lean) gives **WP for safety** and **TWP for strong termination**. [Carol](docs/Carol.md) uses the proof mode from [Iris-Lean](https://github.com/leanprover-community/iris-lean).

**[Noel and Iris side by side](docs/Interface.md)** · **[Writing specifications](docs/Carol.md)** · [Design and effort](docs/DesignAndEffort.md) · [Modularity experiments](docs/Modularity.md) · [Concurrent job slot](docs/Once.md) · [Modular library design](docs/ModularLibraries.md) · [Fiber toolkit](docs/Fibered.md) · [Roadmap](docs/Roadmap.md) · [Full design](docs/Design.md) · [Proof status](docs/ProofStatus.md) · [Try the callback](Examples/Twice.lean) · [See a concrete language](Examples/Cell.lean)

> [!NOTE]
> This mechanization includes 0 tracked `sorry` terms. The generic WP and TWP unfolding, value, pure-step, sequence, frame, wand and bind rules are checked, as are the concrete physical and lock protocol steps, the recursive closure and soundness theorems, both safety and strong-termination adequacy, and the closed recursive and concurrent examples.

Use one assertion `P` in a contract, in `inv N P` and in `saved γ P`. A single [resource declaration](docs/ModularLibraries.md) and `InG` select the bank behind both `own γ x` and `own γ op Φ`. [The directory](Examples/Directory/Link.lean) uses names to dispatch a recursive callback. [The concurrent slot](docs/Once.md) transfers its input to one winner. [The comparison with Iris](docs/Interface.md) follows the same operations from a client's point of view.

## A contract you can use twice

Suppose a callback `f` requires `P x` on input `x` and gives you `P y` if it returns `y`. The box `□` makes its contract reusable. Can you pass the first result to `f` again and keep a separate resource `R` throughout?

```lean
import Noel

open Noel.Carol Noel.Carol.Local Iris.BI

variable [c : Logic]

abbrev Preserves (f : Val → Expr) (P : Val → Assertion) : Assertion :=
  □ ∀ x, { P x } (f x) { y => P y }

theorem twice_frame [c.lang.HasSeq] (f : Val → Expr) (P : Val → Assertion)
    (x : Val) (R : Assertion) :
    Preserves f P ∗ P x ∗ R ⊢ WP (f (f x)) { r => P r ∗ R } := by
  iintro ⟨#Hf, Hx, HR⟩
  wp_apply Hf using [Hx] as y Hy
  wp_apply Hf using [Hy] as r Hr
  iframe
```

In this program position, `f (f x)` means `seq (f x) f`. Run `f x` first. If it returns `y`, run `f y`. Carol inserts the sequencing operation supplied by `[c.lang.HasSeq]`. Ordinary Lean would reject the nested application because `f x` has type `Expr` and `f` expects a `Val`.

After the first `wp_apply`, the [proof state](Tests/Display.lean) contains `Hy : P y` and `HR : R`. The remaining goal is `WP (f y) { r => P r ∗ R }`. The second call uses `Hy`, and `iframe` combines `Hr : P r` with `HR`. The local instance `[c : Logic]` supplies `Val`, `Expr` and `Assertion`. [Cell](Examples/Cell.lean) gives a concrete instance.

**Proof status.** This is a partial-correctness example. Neither call is required to terminate. The script compiles, and `#print axioms twice_frame` reports no `sorryAx` dependency. The [unframed proof](Examples/Twice.lean) uses the same callback contract. An independent [execution test](Tests/Execution.lean) uses a callback that adds one. It checks both calls, on `x` and `x + 1`, and the final result `x + 2`. These two checks have no `sorryAx` dependency.

| What to express | Safety | Strong termination |
|---|---|---|
| Contract | `{ P } e { v => Q v }` | `TOTAL { P } e { v => Q v }` |
| Contract with a mask | `{ P } e @ E { v => Q v }` | `TOTAL { P } e @ E { v => Q v }` |
| Goal | `WP e { v => Q v }` | `TWP e { v => Q v }` |
| Goal with a mask | `WP e @ E { v => Q v }` | `TWP e @ E { v => Q v }` |

Omit `@ E` for the full mask `⊤`. Use `{ R }` when the result is irrelevant. [Writing specifications with Carol](docs/Carol.md) includes a callback returned by another program.

[Notation.lean](Noel/Carol/Notation.lean) defines all four forms plus `uniform`. [Tactics.lean](Noel/Carol/Tactics.lean) implements `wp_apply`, `wp_ret` and `wp_library`. The [Carol source map](docs/Carol.md#where-to-find-a-definition) locates the remaining definitions. The [display tests](Tests/Display.lean) check the proof state before and after each call.

## Run the project

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer. The toolchain file selects Lean 4.34.1. The Lake manifest pins Iris-Lean and its transitive dependencies.

```sh
git clone https://github.com/Wybxc/Noel.git
cd Noel
lake build
python3 scripts/check.py --strict
lake env lean -DwarningAsError=true scripts/Positivity.lean
lake env lean --run scripts/Modularity.lean
python3 scripts/decision.py
python3 scripts/progress.py
```

The first build fetches dependencies. The default Lake targets build the library, examples and negative tests. No Rattle installation or AnTT compiler is required.

* `lake env lean scripts/Audit.lean` prints the axiom dependencies of named checkpoints.
* `python3 scripts/check.py` checks the [ledger](docs/ProofStatus.md) against proof holes and Lean's transitive dependency reports. It compiles the complete examples in this README and the Carol guide. It also checks that quoted library code and proof states match the examples and tests.
* `python3 scripts/check.py --strict` is the release gate. It checks that no proof holes remain and that all audited checkpoints are clean.
* `lake env lean -DwarningAsError=true scripts/Positivity.lean` checks the kernel's rejection of an invalid recursive type in isolation.
* `lake env lean --run scripts/Modularity.lean` runs the [five higher-order and concurrency experiments](docs/Modularity.md#running-the-programs) and checks that deliberately broken variants are detected.
* `python3 scripts/decision.py` compares a greatest fixed point with exhaustive reachability on 2,304 closed queries and checks 384 open-client queries against all compatible implementations in a finite language.
* `python3 scripts/progress.py` separates scheduling fairness from propagation, checks a detached worker and a reactive server, and enumerates message-passing outcomes.

## What is fixed

[Design and effort](docs/DesignAndEffort.md) describes the checked foundation and the next library work. The examples below exercise the interfaces.

* [Non-tail recursion](Examples/Recursion.lean) uses a recursive result and performs another operation. The body proof is independent of `sorryAx`. Its export as a WP uses the checked soundness theorem.
* [Concrete storage](Noel/Vault/Resource.lean) fixes the resource carrier, tokens and fresh-name policy. Initial resource validity is checked.
* [Generic spin lock](Examples/Lock.lean) protects a linear resource paired with a boxed callback. Only allocation needs [packing evidence](docs/Modularity.md#a-spin-lock-with-an-abstract-payload). [Two callers](Examples/Shared/LinkedLock.lean) share a recursive callback under the same lock.
* [Recursive map client](Examples/Map/Client.lean) imports an interface and proves the recursive body without access to the library implementation.
* [Landin’s knot](Examples/Landin.lean) writes a code pointer into a cell and realizes the loaded [callback contract](Examples/Landin/Interface.lean) through a guarded family of entry steps.
* [One-shot job slot](Examples/Once.lean) lets a callback re-enter a shared slot. A single successful CAS transfers its input.
* [Concurrent counter](Examples/Counter.lean) forks a worker and shares a CAS loop. Its [retry proof](Examples/Counter/Retry.lean) is independent of the invariant implementation.
* [Closed execution](Examples/Closed.lean) connects a one-cell memory algebra, code, two calls and the physical safety statement. Both the safety and total-execution variants are checked.

## Where the ideas live

| Question | Start here |
|---|---|
| How does this compare with Iris and Rattle? | [Trade-offs](docs/Design.md#comparison-with-iris) and [source map](docs/Design.md#15-source-map) |
| How do the rules generalize to parameters? | [Varying masks](docs/Fibered.md#indexed-updates), [fixed points](docs/Fibered.md#indexed-fixed-points) and [WP lifting](docs/Fibered.md#wp-lifting) |
| How does the fibered model affect clients? | [A parameter-dependent frame and a destructive counterexample](docs/Fibered.md) |
| Why keep WP open? | [Decision experiment](docs/Design.md#2-decision-experiment) and [WP](Noel/Program/WP.lean) |
| How can a recursive function call a separately proved library? | [The map experiment](docs/Modularity.md#recursive-callbacks-through-a-separate-map-library) |
| What replaces Löb induction for recursive code? | [Named entries and the progress argument](docs/Design.md#10-recursion-and-linking) |
| What can a shared cell store? | [Stored callbacks](docs/Design.md#4-stored-callbacks) and [formula codes](Noel/Vault/Representation.lean) |
| What is actually checked? | [Proof ledger](docs/ProofStatus.md) and [named checkpoints](scripts/Audit.lean) |
| How could Noel work in HOL? | [Dependent data, evidence and the HOL4 experiment](docs/HOL.md) |
| What can move between models or sets of assumptions? | [Transport laws and checked counterexamples](docs/FiberAndLibraries.md) |
| How can independent libraries share a model? | [Typed names, formula operations and uniform WP](docs/ModularLibraries.md) |
| What should contributors work on next? | [Implementation order](docs/Design.md#12-implementation-order) |

## What a client imports

Open [the local scope](Noel/Carol/Notation.lean) to write contracts as ordinary Lean definitions. A [logic instance](Noel/Carol/Logic.lean) supplies the current world and any pending specifications. The [one-cell example](Examples/Cell.lean) proves both return paths. The [native BI](Noel/Core/BI/Base.lean), [predicate families](Noel/Core/Fiber.lean) and [fixed points](Noel/Core/FixedPoint.lean) have no upstream logic dependency. [Carol](Noel/Carol/Bridge.lean) translates them for the proof mode when its scope is open. The rest of the semantic stack reuses Iris-Lean's set and namespace utilities. [The import test](Tests/Boundary.lean) guards this boundary.

## Modules

The [repository map](docs/Design.md#repository-map) links each operation to its defining Lean module.

| Module | Role |
|---|---|
| [Core](Noel/Core) | Resources, native BI, predicate families, updates, fixed points and framing |
| [Ghost](Noel/Ghost) | One resource signature for ownership, transport and saved predicates |
| [Vault](Noel/Vault) | Interpreted storage, the invariant table and assertion-level access |
| [Program](Noel/Program) | The language interface, open WP, rules and concurrent adequacy |
| [Canon](Noel/Canon) | Named recursive specifications justified by actual steps and an external closure |
| [Carol](Noel/Carol) | [Notation, printing and proof tactics](docs/Carol.md#where-to-find-a-definition) built on the Iris Proof Mode |

## Sources and influences

* [Iris](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf) supplies the reference design for open WP, masks, invariants, and fork obligations.
* [Nola](https://shiatsumat.github.io/papers/pldi2025-nola.pdf) motivates the distinction between stored descriptions and their semantic interpretation.
* [Iris-Lean](https://github.com/leanprover-community/iris-lean/tree/04b7689c294bb1dd6401e2dd53b337871934ea47/Iris) is a pinned dependency. [Iris in Lean](https://arxiv.org/abs/2609.24252) and [MoSeL](https://iris-project.org/pdfs/2018-icfp-mosel-final.pdf) inform the reuse of its proof mode.
* [rattle](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic) provides implementation examples of stored formulas, recursive calls and termination measures.
* [Program Logics à la Carte](https://maxv.dk/program_logics_a_la_carte.pdf) informs linear continuations. [XCAP](https://flint.cs.yale.edu/flint/publications/xcap.pdf) motivates the code-pointer example.
* [Fibered Separation Logic](https://arxiv.org/abs/2611.08685) motivates indexed predicates and a universal property for framing.
* [Iris on Indirection Theory](https://arxiv.org/abs/2610.41202) motivates the [experiment with represented ghost cells](docs/Design.md#extensible-ghost-cells).
* [Dependently Typed Higher-Order Logic](https://doi.org/10.1145/3771725) informs the [HOL exploration](docs/HOL.md) and how Vault retains witnesses through equality.
* [Lilo](https://iris-project.org/pdfs/2025-oopsla-lilo.pdf) and [Cosmo](https://iris-project.org/pdfs/2020-icfp-cosmo-final.pdf) inform our longer-term goals for liveness and weak memory.

The [source map](docs/Design.md#15-source-map) links individual implementation decisions to their sources.

## Scope

The first target is concurrent safety and strong total correctness. The [roadmap](docs/Roadmap.md) distinguishes those verified guarantees from fair main return, per-request liveness and weak memory. The [execution layer](Noel/Program/Progress.lean) proves a conditional response lemma for one worker. The whole-pool safety and termination theorems are checked. The [adapter test](Tests/BI.lean) refutes the general Löb rule for every concrete resource model. The design intentionally restricts same-world storage to represented data. It makes no claim of complete Iris expressiveness, fair-return or liveness guarantees beyond the stated hypotheses, weak memory, or a finished proof mode.

The project does not yet declare a license for its original files. Dependencies retain their own licenses.
