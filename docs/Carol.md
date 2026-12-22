# Writing specifications with Carol

Start with an ordinary Lean definition. Read `{ P } e { v => Q v }` as “give the program `P` and receive `Q v` if it returns `v`.” A safety contract rules out getting stuck but permits divergence. Prefix the triple with `TOTAL` to require strong termination as well.

## A reusable callback

```lean
import Noel
open Noel.Carol Noel.Carol.Local Iris.BI

variable [c : Logic]

abbrev Preserves (f : Val → Expr) (P : Val → Assertion) : Assertion :=
  □ ∀ x, { P x } (f x) { y => P y }

def MakeCallback (make : Expr) (call : Val → Val → Expr)
    (P : Val → Assertion) : Assertion :=
  { emp } make { f => Preserves (call f) P }

example [c.lang.HasSeq] (f : Val → Expr) (P : Val → Assertion) (x : Val) :
    Preserves f P ∗ P x ⊢ WP (f (f x)) { y => P y } := by
  iintro ⟨#Hf, Hx⟩
  wp_apply Hf using [Hx] as y Hy
  iapply Hf
  iexact Hy
```

`Preserves f P` requires `P x` for each input `x`. If the call returns `y`, it provides `P y`. The box `□` lets the caller reuse the contract. The first result supplies the precondition for the second call. `MakeCallback` shows the same specification used as a result.

The local instance `[c : Logic]` supplies the types `Expr`, `Val` and `Assertion`. For a language with sequential composition, `[c.lang.HasSeq]` justifies the evaluation order of `seq`. Ordinary contracts can be defined without this extra assumption. `abbrev` makes the contract transparent to proof mode. Use `def` when the client should work through lemmas.

After the first `wp_apply` the [checked proof state](../Tests/Display.lean) reads

```text
□Hf : ∀ x, { P x } (f x) { y => P y }
∗Hy : P y
⊢ WP (f y) { y => P y }
```

The prefixes on the left indicate reusable and spatial hypotheses. The name `y` in `f y` refers to the first result. The binder in the final braces scopes over the second result only.

## Writing calls and finding the next one

In a program position, `g (f x)` can run a computation before calling `g`. With `f g : Val → Expr`, it means `seq (f x) g`. Carol tries ordinary Lean application first. If `f x` already yields a value accepted by `g`, the program contains no extra sequencing step. Write `seq e k` explicitly when you want to show the continuation, especially when a language uses the same type for values and expressions.

A language can also give meaning to a value in function position. In [Cell](../Examples/Cell.lean), a function address is a natural number. The next proof calls two such addresses in sequence.

```lean
import Examples.Cell
open Noel Noel.Cell Noel.Carol Iris.BI
open scoped Noel.Carol.Local

variable {ρ : Code} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World (lang ρ) A) (f g x : Nat) (P : Nat → A)

example : letI := Local.ofWorld w
    ({ P x } (f x) { v => P v }) ∗ (∀ v, { P v } (g v) { r => P r }) ∗ P x ⊢
      WP (g (f x)) { r => P r } := by
  letI := Local.ofWorld w
  iintro ⟨Hf,Hg,Hx⟩
  wp_apply Hf using [Hx] as y Hy
  iapply Hg
  iexact Hy
```

The four program forms below select this syntax automatically. Use `program(…)` to construct a program separately. The extension handles nested unary calls. It installs no coercion on naturals. In a precondition, a pure fact, or an ordinary Lean definition, `f x` still requires a Lean function.

For `WP (h (g (f x))) @ E { r => P r }`, the contract chosen in `wp_apply` determines how much to do.

| Chosen contract covers | Remaining goal on result `y` |
|---|---|
| `f x` | `WP (h (g y)) @ E { r => P r }` |
| `g (f x)` | `WP (h y) @ E { r => P r }` |
| `h (g (f x))` | `P y` |

A contract for `g x` cannot skip the computation of `f x`. The language supplies [evaluation frames](../Noel/Program/Context.lean) identifying where execution can proceed. Carol tries the innermost such position first, works outward, and finally tries the whole program. Unsuccessful attempts restore the original resources. The [tests](../Tests/Focus.lean) also reject a choice branch and a forked child as positions in the parent.

When a precondition is a named bundle of resources, `wp_apply` first tries to frame it as a unit. If that fails, it can open a transparent `abbrev` such as the [slot handle](../Examples/Once/Client.lean). It can follow successive abbreviations after selecting an entry, as in `wp_apply IH $$ %(Request.job n) using [HP] as v ⟨%hv,HP⟩`. It accepts a complete package defined with `def` but will leave that definition folded when searching for inputs. [Bundle tests](../Tests/Carol.lean) cover both cases. The search uses only the named spatial hypotheses and the persistent context. A failed search reports the contract, selected inputs and original goal.

## Masks and total correctness

| Input | Partial correctness | Total correctness |
|---|---|---|
| Given a resource | `{ P } e { R }` | `TOTAL { P } e { R }` |
| With an explicit mask | `{ P } e @ E { v => Q v }` | `TOTAL { P } e @ E { v => Q v }` |
| Goal | `WP e { R }` | `TWP e { R }` |
| Goal with a mask | `WP e @ E { v => Q v }` | `TWP e @ E { v => Q v }` |

`TOTAL` always introduces a triple with a precondition. `TWP` always introduces a weakest precondition. Use `TOTAL { P } e { R }` for a caller that supplies `P`. While proving the call, the corresponding goal after introducing `P` is `TWP e { R }`.

* Omit `@ E` for the full mask `⊤`. Write a compound mask as `@ (⊤ \ nclose N)`. A mask records which invariants are available to open.
* Parenthesize compound programs, for example `(f x)`. The position accepts a single Lean term at maximum precedence.
* Use `{ R }` for a fixed result assertion and `{ v => Q v }` to apply a result predicate. The latter also works when `Q v` is itself a contract.

The triple is an assertion that can be passed to a client. Prefix it with `⊢` to state a Lean proposition about its validity. For example, this proof packages an implementation theorem as a contract with the same mask.

```lean
import Noel
open Noel.Carol Noel.Carol.Local Iris.BI Iris.Std

variable [c : Logic] (P : Assertion) (e : Expr) (E : CoPset) (Q : Val → Assertion)

example (h : P ⊢ WP e @ E { v => Q v }) : ⊢ { P } e @ E { v => Q v } := by
  istart
  iintro HP
  iapply h
  iexact HP
```

A reusable total contract can be applied twice under a fixed mask. The same tactic handles both calls.

```lean
import Noel
open Noel.Carol Noel.Carol.Local Iris.BI Iris.Std

variable [c : Logic] (E : CoPset) (P : Val → Assertion)

abbrev TotalStep (f : Val → Expr) : Assertion :=
  □ ∀ x, TOTAL { P x } (f x) @ E { y => P y }

example [c.lang.HasSeq] (f : Val → Expr) (x : Val) :
    TotalStep E P f ∗ P x ⊢ TWP (f (f x)) @ E { y => P y } := by
  iintro ⟨#Hf, Hx⟩
  wp_apply Hf using [Hx] as y Hy
  wp_apply Hf using [Hy] as z Hz
  iexact Hz

example (x : Val) :
    P x ⊢ TWP (c.lang.ofVal x) @ E { v => P v } := by
  iintro Hx
  wp_ret
  iexact Hx
```

`wp_apply H using [H₁ H₂] as v pat` selects the contract and its spatial inputs. Use `[]` when only reusable hypotheses or `emp` are needed. Use `⟨%h, HR⟩` to unpack a returned pure fact and a resource. Each continuation keeps the goal's mode and mask. A different mask needs a justified mask change. A safety contract cannot prove termination. Apply `wp_ret` to a value. It reduces the postcondition at that value so that the next tactic sees the returned resources.

The [context rules](../Noel/Program/Rules.lean) for nested WP and TWP use checked bind theorems for both fixed points. The [library binder](ModularLibraries.md#uniform-partial-correctness) preserves the same goal and hypothesis display inside a recursive proof.

## Supplying the environment

Most clients use the environment provided by a language. In the [shared machine](../Examples/Shared/Machine.lean) a model selects a resource layout and a program selects a code table. The following file uses the public interface of [Landin’s knot](../Examples/Landin/Interface.lean).

```lean
import Examples.Landin.Interface
open Noel.Shared Noel.Shared.Landin Noel.Cell
open Noel.Carol Iris.BI
open scoped Noel.Carol.Local

variable [m : Model] [p : Program]

abbrev RunLoaded (n : Nat) : PropS :=
  { WP Expr.load { f => ReturnsZero f } } (dispatch n) { v => ⌜v = 0⌝ }

example (n : Nat) : ⊢ RunLoaded n := by
  unfold RunLoaded
  istart
  iintro Hread
  iapply (applyLoaded n)
  iexact Hread
```

Use `open scoped Noel.Carol.Local` when a language already provides concrete names such as `Expr` and `PropS`. The unqualified `Assertion` in the generic examples is the local carrier. Inside `namespace Noel` write `Local.Assertion` to distinguish it from the model constructor `Noel.Assertion R`.

Use `uniform =>` when the machine already supplies a logic, or `uniform w =>` for a world parameter. Start the proof with `wp_library`. The callback and the result then use the same interpretation. A completed specification remains usable inside this proof. Here the premise is deliberately closed.

```lean
import Noel
open Noel hiding Assertion
open Noel.Carol Noel.Carol.Local Iris.BI Iris.Std

variable {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World L A) (E : CoPset) (e : L.Expr) (Q : L.Val → A)

example : uniform w =>
    (letI := ofWorld w; WP e @ E { v => Q v }) ⊢ WP e @ E { v => Q v } := by
  wp_library
  iintro H
  wp_apply H using [] as v Hv
  iexact Hv
```

The closed premise can enter the current proof by `Hypotheses.known`. The reverse would leak an unfinished assumption. The [scope tests](../Tests/Hypotheses.lean) reject it. TWP always denotes total correctness in the underlying world. An unfinished safety hypothesis provides no decreasing argument for a recursive total proof.

For a recursive family, `recursive_spec` checks the physical entry step and accepts the uniform body directly. See [map](../Examples/Map/Client.lean) and [Landin's knot](../Examples/Landin.lean). For a single entry, [the spin loop](../Examples/Shared/SpinLock.lean) and [the CAS retry](../Examples/Counter/Retry.lean) use `loop_spec`. Their induction hypothesis is one boxed triple. Use `iapply IH` without producing a dummy argument. In a body proof, `iapply wp_update` lets `imod` perform a same-mask update. Ordinary clients call uniform theorems directly. The library binder selects any pending hypotheses for recursive proofs.

## How Lean chooses a reading

`□`, `∗`, `-∗` and `⌜…⌝` enter assertion syntax in the local scope. The contents of preconditions, postconditions and entailments are assertions too. Write `: Assertion` or a transparent alias for the active carrier, such as `: PropS`, on a definition whose outermost connective has a Lean meaning, such as `∀`, `→`, `∧` or `∨`. A Lean proposition inside `⌜…⌝` retains its usual meaning. For example, `⌜1 ≤ v ∧ v ≤ 2⌝ ∗ receipt i` combines a pure bound with the worker's receipt.

A definition that mentions resources alone needs no program environment. A known result type carrying Noel's BI lets the same notation work in a resource library.

```lean
import Noel
open Noel Noel.Carol Iris.BI
open scoped Noel.Carol.Local

variable {A : Type} [Noel.BI A] [Persistence A]

def family (P : Nat → A) : A := ∀ i, P i ∨ P (i + 1)

example (P : Nat → A) (i : Nat) : family P ⊢ P i ∨ P (i + 1) := by
  iintro H
  iunfold family at H
  iapply H
```

When rebinding the world inside a generic definition, the types of `f` and `P` may still mention the outer environment. Give a standalone use of a named contract an expected type, for example `let h : Assertion := Preserves f P`. Without that type, Lean can try to infer the outer instance from the arguments and reject the application. The precondition and postcondition of a triple already supply this type. [The scope regression](../Tests/Notation.lean) checks that the inner application really denotes the active judgment.

The [printer](../Noel/Carol/Display.lean) shows nested calls in program positions, retains triples through proof-mode introductions and reconstructs the postcondition after a call. It omits a full mask and an unused result binder. It shows a lexical binding for a contract from another environment. An explicit semantic WP outside the current interpretation keeps its explicit form. Setting `pp.explicit` lets you inspect the underlying applications.

## Where to find a definition

| Looking for | Source |
|---|---|
| `WP`, `TWP`, triples, `TOTAL`, masks, result binders, `uniform` | [Notation](../Noel/Carol/Notation.lean) |
| `Logic`, `ofWorld`, `Val`, `Expr`, `Assertion` | [Logic](../Noel/Carol/Logic.lean) |
| Calls and composition in a program position | [Application](../Noel/Carol/Application.lean) |
| Proof state and nested calls | [Display](../Noel/Carol/Display.lean) |
| Finding the next evaluation position | [Focus](../Noel/Carol/Focus.lean) |
| `wp_apply`, `wp_ret`, `wp_library` and the `wp_update` rule | [Tactics](../Noel/Carol/Tactics.lean) |
| `recursive_spec` and `loop_spec` | [Recursion](../Noel/Carol/Recursion.lean) |
| Adapting Noel's BI to the proof mode | [Bridge](../Noel/Carol/Bridge.lean) |

[Scope tests](../Tests/Notation.lean) and [proof-state snapshots](../Tests/ExperimentDisplay.lean) run in the default build. The documentation check compiles each Lean block in this guide as a separate file.
