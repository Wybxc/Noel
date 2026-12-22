# Noel

Noel is a Lean research skeleton for writing Iris-style contracts without a later obligation in client proofs. One open small-step operator defines **WP for safety** and **TWP for strong termination**. It uses the proof mode from [Iris-Lean](https://github.com/leanprover-community/iris-lean) and separates ordinary specifications from the codes used to store invariant bodies.

**[Writing specifications](docs/Carol.md)** · [Design and effort](docs/DesignAndEffort.md) · [Four modularity experiments](docs/Modularity.md) · [Fibered semantics](docs/Fibered.md) · [Roadmap](docs/Roadmap.md) · [Full design](docs/Design.md) · [Proof status](docs/ProofStatus.md) · [Try the callback](Examples/Twice.lean) · [See a concrete language](Examples/Cell.lean)

> [!WARNING]
> This is an incomplete mechanization. The Lean build includes 29 tracked `sorry` terms. The generic WP and TWP unfolding, value, pure-step, frame and wand rules are checked, as is the body of a non-tail recursive example. The concrete Vault resource, invariant access and allocation, program rules, recursive group theorem and adequacy still have proof obligations. Examples using those rules are demonstrations of the interface.

## A contract you can call twice

The caller gives the callback a resource satisfying `P x`. If the callback returns `y`, it must give back `P y`. The box `□` lets the caller use that contract twice. The resource itself is consumed on each call.

```lean
import Noel

open Noel.Carol Noel.Carol.Local Iris.BI

variable [c : Logic] (f : Val → Expr) (P : Val → Assertion)

abbrev Preserves : Assertion :=
  □ ∀ x, { P x } (f x) { y => P y }

example [c.lang.HasSeq] (x : Val) (R : Assertion) :
    Preserves f P ∗ P x ∗ R ⊢ WP (seq (f x) f) { r => P r ∗ R } := by
  iintro ⟨#Hf, Hx, HR⟩
  wp_apply Hf using [Hx] as y Hy
  wp_apply Hf using [Hy] as r Hr
  iframe
```

The first call turns `Hx` into `Hy`. The second turns `Hy` into `Hr`. The unrelated frame `HR` survives both calls. [The concrete machine](Examples/Cell.lean) supplies a particular language and interpretation. Here `[c : Logic]` lets the same contract work in any such environment. `Assertion`, `Val` and `Expr` are the local types.

| What to express | Safety | Strong termination |
|---|---|---|
| Contract | `{ P } e { v => Q v }` | `TOTAL { P } e { v => Q v }` |
| Goal with an explicit mask | `WP e @ E { R }` | `TWP e @ E { R }` |

See [Writing specifications with Carol](docs/Carol.md) for complete examples, including a callback returned by another program. All four forms accept `@ E` immediately after the program. Omit it for the full mask. Use `{ R }` when the result is irrelevant. The [display tests](Tests/Display.lean) compare the proof state with these spellings before and after `wp_apply`.

## Run the project

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer. The toolchain file selects Lean 4.33.1. The Lake manifest pins Iris-Lean and its transitive dependencies.

```sh
git clone https://github.com/Wybxc/Noel.git
cd Noel
lake build
python3 scripts/check.py
lake env lean --run scripts/Modularity.lean
python3 scripts/decision.py
python3 scripts/progress.py
```

The first build fetches dependencies. Warnings for tracked proof holes are expected. The default Lake targets build the library, examples and negative tests. No Rattle installation or AnTT compiler is required.

* `lake env lean scripts/Audit.lean` prints the axiom dependencies of named checkpoints.
* `python3 scripts/check.py` checks the [ledger](docs/ProofStatus.md) against proof holes and Lean's transitive dependency reports. It also compiles the complete examples in this README and the Carol guide.
* `python3 scripts/check.py --strict` fails while holes remain. Use it as the eventual release check.
* `lake env lean --run scripts/Modularity.lean` runs the [four higher-order and concurrency experiments](docs/Modularity.md#running-the-programs) and checks that deliberately broken variants are detected.
* `python3 scripts/decision.py` compares a greatest fixed point with exhaustive reachability on 2,304 closed queries and checks 384 open-client queries against all compatible implementations in a finite language.
* `python3 scripts/progress.py` separates scheduling fairness from propagation, checks a detached worker and a reactive server, and enumerates message-passing outcomes.

## What is fixed

[Design and effort](docs/DesignAndEffort.md) gives the construction behind each design choice and what remains to prove. The examples below exercise the interfaces.

* [Non-tail recursion](Examples/Recursion.lean) uses a recursive result and performs another operation. The body proof is independent of `sorryAx`. Its export as a WP uses a pending soundness theorem.
* [Concrete storage](Noel/Vault/Resource.lean) fixes the resource carrier, tokens and fresh-name policy. Initial resource validity is checked.
* [Generic spin lock](Examples/Lock.lean) protects a linear resource paired with a boxed callback. Only allocation needs [packing evidence](docs/Modularity.md#a-spin-lock-with-an-abstract-payload). [Two callers](Examples/Shared/LinkedLock.lean) share a recursive callback under the same lock.
* [Recursive map client](Examples/Map/Client.lean) imports an interface and proves the recursive body without access to the library implementation.
* [Landin’s knot](Examples/Landin.lean) writes a code pointer into a cell and realizes the loaded [callback contract](Examples/Landin/Interface.lean) through a guarded family of entry steps.
* [Concurrent counter](Examples/Counter.lean) forks a worker and shares a CAS loop. Its [retry proof](Examples/Counter/Retry.lean) is independent of the invariant implementation.
* [Closed execution](Examples/Closed.lean) connects a one-cell memory algebra, code, two calls and the physical safety statement. This example depends on pending proofs.

## Where the ideas live

| Question | Start here |
|---|---|
| How does this compare with Iris and Rattle? | [Trade-offs](docs/Design.md#comparison-with-iris) and [source map](docs/Design.md#15-source-map) |
| How is Fiber used by the logic? | [Indexed updates](docs/Fibered.md#indexed-updates), [fixed points](docs/Fibered.md#indexed-fixed-points) and [WP lifting](docs/Fibered.md#wp-lifting) |
| How does the fibered model affect clients? | [A parameter-dependent frame and a destructive counterexample](docs/Fibered.md) |
| Why keep WP open? | [Decision experiment](docs/Design.md#2-decision-experiment) and [WP](Noel/Program/WP.lean) |
| How can a recursive function call a separately proved library? | [The map experiment](docs/Modularity.md#recursive-callbacks-through-a-separate-map-library) |
| What replaces Löb induction for recursive code? | [Named entries and the progress argument](docs/Design.md#10-recursion-and-linking) |
| What can a shared cell store? | [Stored callbacks](docs/Design.md#4-stored-callbacks) and [formula codes](Noel/Vault/Representation.lean) |
| What is actually checked? | [Proof ledger](docs/ProofStatus.md) and [named checkpoints](scripts/Audit.lean) |
| How could Noel work in HOL? | [Dependent data, evidence and the HOL4 experiment](docs/HOL.md) |
| How do I fill in the skeleton? | [Implementation order](docs/Design.md#12-implementation-order) |

## What a client imports

Open [the local scope](Noel/Carol/Local.lean) to write contracts as ordinary Lean definitions. A [logic instance](Noel/Carol/Context.lean) supplies the current world and stage. The [one-cell example](Examples/Cell.lean) proves both return paths. The [native BI](Noel/Core/BI/Base.lean), [predicate families](Noel/Core/Fiber.lean) and [fixed points](Noel/Core/FixedPoint.lean) have no upstream logic dependency. [Carol](Noel/Carol/Bridge.lean) translates them for the proof mode when its scope is open. The rest of the semantic stack reuses Iris-Lean's set and namespace utilities. [The import test](Tests/Boundary.lean) guards this boundary.

## Modules

| Module | Role |
|---|---|
| [Core](Noel/Core) | Resources, native BI, predicate families, indexed updates, fixed points and lifting |
| [Vault](Noel/Vault) | A representation for stored bodies, an interpretation and the invariant resource |
| [Program](Noel/Program) | The language interface, open WP, rules and concurrent adequacy |
| [Canon](Noel/Canon) | Named recursive specifications justified by actual steps and an external closure |
| [Carol](Noel/Carol) | Contract notation and call tactics built on the Iris Proof Mode |

## Sources and influences

* [Iris](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf) supplies the reference design for open WP, masks, invariants, and fork obligations.
* [Nola](https://shiatsumat.github.io/papers/pldi2025-nola.pdf) motivates the distinction between stored descriptions and their semantic interpretation.
* [Iris-Lean](https://github.com/leanprover-community/iris-lean/tree/ec3bd660b7c19d1f6540d8777cff02925f82114f/Iris) is a pinned dependency. [Iris in Lean](https://arxiv.org/abs/2609.24252) and [MoSeL](https://iris-project.org/pdfs/2018-icfp-mosel-final.pdf) inform the reuse of its proof mode.
* [rattle](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic) provides implementation examples of stored formulas, recursive calls and termination measures.
* [Program Logics à la Carte](https://maxv.dk/program_logics_a_la_carte.pdf) informs linear continuations. [XCAP](https://flint.cs.yale.edu/flint/publications/xcap.pdf) motivates the code-pointer example.
* [Fibered Separation Logic](https://arxiv.org/abs/2611.08685) motivates indexed predicates and a universal property for framing.
* [Iris on Indirection Theory](https://arxiv.org/abs/2610.41202) motivates the [experiment with represented ghost cells](docs/Design.md#extensible-ghost-cells).
* [Dependently Typed Higher-Order Logic](https://doi.org/10.1145/3771725) informs the [HOL exploration](docs/HOL.md) and how Vault retains witnesses through equality.
* [Lilo](https://iris-project.org/pdfs/2025-oopsla-lilo.pdf) and [Cosmo](https://iris-project.org/pdfs/2020-icfp-cosmo-final.pdf) inform our longer-term goals for liveness and weak memory.

The [source map](docs/Design.md#15-source-map) links individual implementation decisions to their sources.

## Scope

The first target is concurrent safety and partial correctness. The [roadmap](docs/Roadmap.md) distinguishes strong total correctness, fair main return, per-request liveness and weak memory. The [execution layer](Noel/Program/Progress.lean) already proves a conditional response lemma for one worker. The whole-pool termination proof is pending. The [adapter test](Tests/BI.lean) refutes the general Löb rule for every concrete resource model. The design intentionally restricts same-world storage to represented data. It makes no claim of complete Iris expressiveness, termination, or a finished proof mode.

The project does not yet declare a license for its original files. Dependencies retain their own licenses.
