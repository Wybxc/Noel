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
    Preserves f P ∗ P x ⊢ WP (seq (f x) f) { y => P y } := by
  iintro ⟨#Hf, Hx⟩
  wp_apply Hf using [Hx] as y Hy
  iapply Hf
  iexact Hy
```

`Preserves f P` says that a call on `x` consumes `P x` and returns `P y` at its result `y`. The caller can invoke the callback again because of `□`. The caller must provide the resource again because `P x` sits inside the triple. `MakeCallback` shows the same specification used as a result.

The local instance `[c : Logic]` supplies the types `Expr`, `Val` and `Assertion`. For a language with sequential composition, `[c.lang.HasSeq]` justifies the evaluation order of `seq`. Ordinary contracts can be defined without this extra assumption. `abbrev` makes the contract transparent to proof mode. Use `def` when the client should work through lemmas.

After the first `wp_apply` the [checked proof state](../Tests/Display.lean) reads

```text
□Hf : ∀ x, { P x } (f x) { y => P y }
∗Hy : P y
⊢ WP (f y) { y => P y }
```

The prefixes on the left indicate reusable and spatial hypotheses. The name `y` in `f y` refers to the first result. The binder in the final braces scopes over the second result only.

## Masks and total correctness

| Input | Partial correctness | Total correctness |
|---|---|---|
| Given a resource | `{ P } e { R }` | `TOTAL { P } e { R }` |
| With an explicit mask | `{ P } e @ E { v => Q v }` | `TOTAL { P } e @ E { v => Q v }` |
| Goal | `WP e { R }` | `TWP e { R }` |
| Goal with a mask | `WP e @ E { v => Q v }` | `TWP e @ E { v => Q v }` |

`TOTAL` always introduces a triple with a precondition. `TWP` always introduces a weakest precondition. For example, `TOTAL { P } e { R }` means `P -∗ TWP e { R }`. To migrate an earlier total triple, change its leading keyword to `TOTAL`. Leave all WP goals as written.

* Omit `@ E` for the full mask `⊤`. Write a compound mask as `@ (⊤ \ nclose N)`. A mask records which invariants are available to open.
* Parenthesize compound programs, for example `(f x)`. The position accepts a single Lean term at maximum precedence.
* Use `{ R }` for a fixed result assertion and `{ v => Q v }` to apply a result predicate. The latter also works when `Q v` is itself a contract.
* A triple has type `Assertion`. Its meaning is a separating implication into the corresponding WP. A theorem `P ⊢ WP e { R }` is Lean evidence of entailment. A theorem `⊢ { P } e { R }` states validity of the triple.

```lean
import Noel
open Noel.Carol Noel.Carol.Local Iris.BI Iris.Std

variable [c : Logic] (E : CoPset) (P : Val → Assertion)

abbrev TotalStep (f : Val → Expr) : Assertion :=
  □ ∀ x, TOTAL { P x } (f x) @ E { y => P y }

example [c.lang.HasSeq] (f : Val → Expr) (x : Val) :
    TotalStep E P f ∗ P x ⊢ TWP (seq (f x) f) @ E { y => P y } := by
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

`wp_apply H using [H₁ H₂] as v pat` selects the contract and its spatial inputs. Use `[]` when only reusable hypotheses or `emp` are needed. Use `⟨%h, HR⟩` to unpack a returned pure fact and a resource. The tactic tries the head of a sequence, then the whole program. An unsuccessful attempt rolls back the resource split. Each continuation keeps the goal's mode and mask. A different mask needs a justified mask change. A safety contract cannot prove termination.

The [two total rules](../Noel/Program/Rules.lean) for a general context and a sequence share the pending bind proof R2. The value rule uses the checked total value equation. See the [ledger](ProofStatus.md) for the exact dependencies.

## Supplying the environment

Most clients use the environment provided by a language. In the [shared machine](../Examples/Shared/Machine.lean) a program selects a code table. The following file uses the public interface of [Landin’s knot](../Examples/Landin/Interface.lean).

```lean
import Examples.Landin.Interface
open Noel.Shared Noel.Shared.Landin Noel.Cell
open Noel.Carol Iris.BI
open scoped Noel.Carol.Local

variable [p : Program]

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

At a provider boundary, `ofWorld w` selects ordinary safety and `ofStage σ` selects the interpretation of an unfinished recursive proof. Both choices are lexical. In a theorem, a `letI` in the type scopes over that type. Repeat it inside the proof when writing or displaying new local judgments there.

```lean
import Noel
open Noel hiding Assertion
open Noel.Carol Noel.Carol.Local Iris.BI Iris.Std

variable {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World L A) (σ : Canon.Stage w) (E : CoPset) (e : L.Expr) (Q : L.Val → A)

example :
    letI := ofStage σ
    (letI := ofWorld w; WP e @ E { v => Q v }) ⊢ WP e @ E { v => Q v } := by
  letI := ofStage σ
  iintro H
  wp_apply H using [] as v Hv
  iexact Hv
```

The closed premise can enter the current stage by `Stage.known`. The reverse would leak an unfinished assumption. The [stage tests](../Tests/Stage.lean) reject it. TWP always denotes total correctness in the underlying world. An unfinished safety hypothesis provides no decreasing argument for a recursive total proof.

## How Lean chooses a reading

`□`, `∗`, `-∗` and `⌜…⌝` enter assertion syntax in the local scope. The contents of preconditions, postconditions and entailments are assertions too. Write `: Assertion` or a transparent alias for the active carrier, such as `: PropS`, on a definition whose outermost connective has a Lean meaning, such as `∀`, `→`, `∧` or `∨`. A Lean proposition inside `⌜…⌝` retains its usual meaning. For example, `⌜1 ≤ v ∧ v ≤ 2⌝ ∗ receipt i` combines a pure bound with the worker's receipt.

When switching stages inside a generic definition, the types of `f` and `P` may still mention the outer environment. Give a standalone use of a named contract an expected type, for example `let h : Assertion := Preserves f P`. Without that type, Lean can try to infer the old instance from the arguments and reject the application. The precondition and postcondition of a triple already supply this type. [The scope regression](../Tests/Local.lean) checks that the inner application really denotes the new stage.

The [printer](../Noel/Carol/Display.lean) retains triples through proof-mode introductions and reconstructs the postcondition after a call. It omits a full mask and an unused result binder. It shows a lexical binding for a contract from another environment. An explicit semantic WP outside the current interpretation keeps its explicit form. Setting `pp.explicit` lets you inspect the underlying applications.

## Migrating explicit specifications

| Previous source | Local source |
|---|---|
| `iprop(□ ∀ x, SPEC[w] { P x } (f x) {{ y, P y }})` | `□ ∀ x, { P x } (f x) { y => P y }` |
| `WP[w,E] e {{ _, R }}` | `WP e @ E { R }` |
| `WP[w] e {{ Q }}` for a function `Q` | `WP e { v => Q v }` |
| `TWP[w,E] e {{ v, Q v }}` | `TWP e @ E { v => Q v }` |

Select the environment once before translating a group of declarations. The [compatibility forms](../Noel/Carol/Notation.lean) remain available for older files and explicit semantic comparisons. [Definitional equality tests](../Tests/Local.lean) and [proof-state snapshots from each experiment](../Tests/ExperimentDisplay.lean) run in the default build. The documentation check compiles each Lean block in this guide as a separate file.
