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

example :
    library w =>
      ({ P x } (f x) { v => P v }) ∗ (∀ v, { P v } (g v) { r => P r }) ∗ P x ⊢
        WP (g (f x)) { r => P r } := by
  wp_library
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

`wp_apply H using [H₁ H₂] as v pat` selects the contract and its spatial inputs. Use `[]` when only reusable hypotheses or `emp` are needed. Use `⟨%h, HR⟩` to unpack a returned pure fact and a resource. Each continuation keeps the goal's mode and mask. A different mask needs a justified mask change. A total contract also proves safety. Carol uses `twp_implies_wp` for that direction alone. Apply `wp_ret` to a value. It reduces the postcondition at that value so that the next tactic sees the returned resources.

The [context rules](../Noel/Program/Rules.lean) for nested WP and TWP use checked bind theorems for both fixed points. The [library binder](ModularLibraries.md#uniform-partial-correctness) preserves the same goal and hypothesis display inside a recursive proof.

## Opening an invariant at an atomic operation

Use `imod` directly in a WP or TWP goal for an update that preserves the current mask. This works under recursive hypotheses too. The language can register `Language.Atomic` once for each primitive that returns a value in every physical successor. In a closed program proof `iinv` can then reduce the mask for the duration of such an operation. The proof must justify inclusion of the namespace in the current mask.

Here is a [checked example](../Tests/Atomic.lean) using a concrete heap read. `pt n` means that the shared word contains `n`. The tactic `iinv` opens the invariant. The postcondition gains a resource obligation to restore the word.

```lean
import Examples.Shared.Machine
open Noel Noel.Cell Noel.Shared Noel.Carol Iris.Std Iris.BI
open scoped Noel.Carol.Local

variable [m : Model] [p : Program]

example (N : Namespace) (n : Nat) (E : CoPset) (h : nclose N ⊆ E) :
    closed (world p.code) => inv N (pt n) ⊢ WP Expr.load @ E { v => ⌜v = n⌝ } := by
  wp_library
  iintro #Hi
  iinv Hi with Hw
  wp_apply (read n) using [Hw] as v ⟨%eq,Hw⟩
  iframe
  ipureintro
  exact eq
```

Immediately after `iinv` the proof mode shows

```text
□Hi : inv N (pt n)
∗Hw : pt n
⊢ WP Expr.load @ (E \ ↑N) { v => pt n ∗ ⌜v = n⌝ }
```

For more control, give a name to the closing wand. In [the total version](../Tests/Atomic.lean), `iinv Hi with Hw Hclose` at full mask produces

```text
□Hi : inv N (pt n)
∗Hw : pt n
∗Hclose : pt n ={⊤ \ ↑N,⊤}=∗ emp
⊢ TWP Expr.load @ (⊤ \ ↑N) { v => |={⊤ \ ↑N,⊤}=> ⌜v = n⌝ }
```

After the load, `imod Hclose $$ Hw with _` returns the word and restores the mask. `imodintro` leaves the desired equality. In both proofs the same `read n` rule proves total correctness. The safety proof uses it without an explicit conversion. [The counter](../Examples/Counter/Protocol.lean) uses an explicit close to restore an existentially quantified row.

An arbitrary local recursive assumption may claim an atomic operation without proving its step. Open the invariant in the completed primitive proof. Apply the resulting specification to a recursive body using `wp_apply`.

## Supplying the environment

With `[c : Logic]` you can use `WP` directly. For a concrete language, put `library w =>` or `closed w =>` in the type of an ordinary Lean declaration. The first lets the caller choose the assumptions at world `w`. The second fixes completed WP. The same syntax works in a named proposition, a field or a nested premise.

```lean
import Noel
open Noel Noel.Carol Iris.BI Iris.Std
open scoped Noel.Carol.Local

variable {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World L A)

theorem applyCallback :
    library w => ∀ (e : L.Expr) (P : A) (E : CoPset),
      (□ { P } e @ E { P }) ∗ P ⊢ WP e @ E { P } := by
  wp_library
  intro e P E
  iintro ⟨#Hf, HP⟩
  wp_apply Hf using [HP] as v HP
  iexact HP

example (e : L.Expr) (P : A) :
    closed w => (□ { P } e { P }) ∗ P ⊢ WP e { P } := by
  wp_library
  exact applyCallback w e P ⊤

example (e : L.Expr) (P : A) :
    library w => (closed w => WP e { P }) ⊢ WP e { P } := by
  wp_library
  iintro H
  wp_apply H using [] as v HP
  iexact HP
```

The term after `=>` determines the scope. In `applyCallback`, the triple and the goal share the same interpretation. In the last example, only the premise is closed. [Carol keeps that choice visible](../Tests/Display.lean) in the proof state. A completed WP can enter a local proof by `Hypotheses.known`. [Scope tests](../Tests/Hypotheses.lean) reject an export in the other direction. TWP always describes strong termination in the underlying world.

**Put callback premises inside the binder.** Write `library w => ∀ f, CallbackSpec f → ClientSpec f`. If you put `(h : CallbackSpec f)` before the theorem’s colon, Lean checks it before reaching `library w =>`. It uses any environment already in scope. Without one, [elaboration fails](../Tests/Storage.lean). A world by itself supplies no default.

The proof after `:=` is a separate term. Start it with `wp_library` to bring the specification’s environment into scope for Carol and calls to other libraries. This also works when a [named law](ModularLibraries.md#uniform-partial-correctness) such as `MapSpec` contains the binder. A direct proof term that already has the required type needs no tactic.

### Sharing an environment across definitions

The [shared machine](../Examples/Shared/Machine.lean) uses a model for the resource layout and a program for the code table. A native Lean `section` can share the caller’s assumptions between a predicate and a proof. Here `RunLoaded` says that reading a callback that always returns zero suffices to dispatch a call returning zero.

```lean
import Examples.Landin.Interface
open Noel Noel.Shared Noel.Shared.Landin Noel.Cell Noel.Carol Iris.BI
open scoped Noel.Carol.Local

variable [m : Model] [p : Program]

section
variable [h : Canon.Hypotheses (world p.code)]
local instance : Local.Logic := Local.ofWorld (world p.code) h

abbrev RunLoaded (n : Nat) : PropS :=
  { WP Expr.load { f => ReturnsZero f } } (dispatch n) { v => ⌜v = 0⌝ }

theorem runLoaded (n : Nat) : ⊢ RunLoaded n := by
  unfold RunLoaded
  istart
  iintro Hread
  iapply (applyLoaded n)
  iexact Hread
end

example (n : Nat) : library (world p.code) => (⊢ RunLoaded n) := by
  wp_library
  exact runLoaded n

example (n : Nat) : closed (world p.code) => (⊢ RunLoaded n) := by
  wp_library
  exact runLoaded n
```

Lean adds the section parameter `h` to both declarations. The local instance ends with the section. The two examples outside it call `runLoaded n` unchanged, once with pending assumptions and once with completed WP.

Use `open scoped Noel.Carol.Local` when the language already provides concrete names such as `Expr` and `PropS`. In generic examples, `Assertion` is the local carrier. Inside `namespace Noel` write `Local.Assertion` to distinguish it from the model constructor `Noel.Assertion R`.

### Closing a recursive proof

For a recursive family, `recursive_spec` checks the physical entry step and accepts the library body directly. See [map](../Examples/Map/Client.lean) and [Landin's knot](../Examples/Landin.lean). For a single entry, [the spin loop](../Examples/Shared/SpinLock.lean) and [the CAS retry](../Examples/Counter/Retry.lean) use `loop_spec`. Their induction hypothesis is one boxed triple. Use `iapply IH` without producing a dummy argument. `imod` performs same-mask updates directly. Ordinary clients call uniform theorems directly. The library binder selects any pending hypotheses for recursive proofs.

## How Lean chooses a reading

`□`, `∗`, `-∗` and `⌜…⌝` enter assertion syntax in the local scope. The contents of preconditions, postconditions and entailments are assertions too. Write `: Assertion` or a transparent alias for the active carrier, such as `: PropS`, on a definition whose outermost connective has a Lean meaning, such as `∀`, `→`, `∧` or `∨`. A Lean proposition inside `⌜…⌝` retains its usual meaning. For example, `⌜1 ≤ v ∧ v ≤ 2⌝ ∗ receipt i` combines a pure bound with the worker's receipt.

Write `inv N (P ∗ □ Q)`, `saved k (P ∧ □ Q)` or `Storable (P ∨ Q) P` directly. The [storage display tests](../Tests/Storage.lean) check these application forms. A mask-changing update `|={E,F}=> P` can appear as an assertion. Within an assertion argument `P ={E,F}=∗ Q` means `P -∗ |={E,F}=> Q`. As a standalone proposition it means `⊢ P ={E,F}=∗ Q`.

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

[Storage notation](../Noel/Carol/Storage.lean) hides the empty family of arguments in `own γ x` and the conversion of a first-order algebra to a signature in `InG s Role M`. It retains every argument of `own k i Φ`. [A mixed proof state](../Tests/Ownership.lean) checks the two forms together.

## Where to find a definition

| Looking for | Source |
|---|---|
| `WP`, `TWP`, triples, `TOTAL`, masks, result binders, `library` and `closed` | [Notation](../Noel/Carol/Notation.lean) |
| `Logic`, `ofWorld`, `Val`, `Expr`, `Assertion` | [Logic](../Noel/Carol/Logic.lean) |
| Calls and composition in a program position | [Application](../Noel/Carol/Application.lean) |
| Proof state and nested calls | [Display](../Noel/Carol/Display.lean) |
| Finding the next evaluation position | [Focus](../Noel/Carol/Focus.lean) |
| `wp_apply`, `wp_ret` and `wp_library` | [Tactics](../Noel/Carol/Tactics.lean) |
| `imod` and `iinv` in program goals | [Updates](../Noel/Carol/Updates.lean) |
| `InG`, `own` display and proof-mode instances for invariants | [Storage](../Noel/Carol/Storage.lean) |
| `recursive_spec` and `loop_spec` | [Recursion](../Noel/Carol/Recursion.lean) |
| Adapting Noel's BI to the proof mode | [Bridge](../Noel/Carol/Bridge.lean) |

[Scope tests](../Tests/Notation.lean) and [proof-state snapshots](../Tests/ExperimentDisplay.lean) run in the default build. The documentation check compiles each Lean block in this guide as a separate file.
