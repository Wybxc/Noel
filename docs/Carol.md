# Writing specifications with Carol

Start with an ordinary Lean definition. Read `{ P } e { v => Q v }` as “give the program `P` and receive `Q v` if it returns `v`.” A safety contract rules out getting stuck but permits divergence. Prefix the triple with `TOTAL` to require strong termination as well.

[Jingle](https://github.com/Wybxc/Jingle) supplies the common BI notation and tactics such as `iintro`, `iapply` and `iframe`. Carol adds program specifications, `wp_apply`, recursive proofs and domain rules for updates and invariants. A Noel client needs only `import Noel`. Opening `Noel.Carol` and `Noel.Carol.Local` is sufficient for ordinary contracts and proof scripts. Examples that name masks explicitly also open `Jingle.Std` for `CoPset`.

## A reusable callback

```lean
import Noel
open Noel.Carol Noel.Carol.Local

variable [c : Logic]

abbrev Preserves (f : Val → Expr) (P : Val → Assertion) : Assertion :=
  ∀ x, { P x } (f x) { y => P y }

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

`Preserves f P` requires `P x` for each input `x`. If the call returns `y`, it provides `P y`. A triple abbreviates `□ (P -∗ WP e { v => Q v })`. The `#` in `#Hf` retains the entire family of triples for both calls. The first result supplies the precondition for the second call. `MakeCallback` shows the same specification used as a result.

The local instance `[c : Logic]` supplies the types `Expr`, `Val` and `Assertion`. The two-call proof quantifies over all languages with sequential composition. Put `[c.lang.HasSeq]` on the theorem or once in a `variable` declaration for a section of such proofs. A single call on an input value needs no sequencing. `abbrev` makes the contract transparent to proof mode. Use `def` when the client should work through lemmas.

After the first `wp_apply` the [checked proof state](../Tests/Display.lean) reads

```text
□Hf : ∀ x, { P x } (f x) { y => P y }
∗Hy : P y
⊢ WP (f y) { y => P y }
```

The prefixes on the left indicate reusable and spatial hypotheses. The name `y` in `f y` refers to the first result. The binder in the final braces scopes over the second result only.

## Writing calls and finding the next one

In a program position, `g (f x)` can run a computation before calling `g`. With `f g : Val → Expr`, it means `seq (f x) g`. Carol tries ordinary Lean application first. If `f x` already yields a value accepted by `g`, the program contains no extra sequencing step. Write `seq e k` explicitly when you want to show the continuation, especially when a language uses the same type for values and expressions.

[HeapLang](HeapLang.md) lets a value appear in function position. Execution requires a closure with a code label and a captured value. The next proof uses two such calls.

```lean
import Noel.HeapLang
open Noel Noel.HeapLang Noel.Carol
open scoped Noel.Carol.Local

variable {ρ : Code} {A : Type} [AssertionLogic A]
variable (w : World (lang ρ) A) (f g x : Val) (P : Val → A)

example [LogicFor w] :
    ({ P x } (f x) { v => P v }) ∗ (∀ v, { P v } (g v) { r => P r }) ∗ P x ⊢
      WP (g (f x)) { r => P r } := by
  iintro ⟨Hf,Hg,Hx⟩
  wp_apply Hf using [Hx] as y Hy
  iapply Hg
  iexact Hy
```

The `lang ρ` in the type of `w` identifies HeapLang. Its [sequencing instance](../Noel/HeapLang/Semantics.lean) and [call instance](../Noel/HeapLang/Notation.lean) supply both operations automatically. The [two-call test](../Tests/HeapLang/Frontend.lean) needs only the usual HeapLang model, program and `[LogicFor (world p.code)]`. A language without sequencing remains usable for WP. It cannot acquire a genuine transition from a returned value to its continuation by typeclass search alone.

WP, TWP and triples select this syntax automatically. Use `program(…)` to construct a program separately. The extension handles nested unary calls. It installs no coercion on heap values. In a precondition, a pure fact, or an ordinary Lean definition, `f x` still requires a Lean function.

For `WP (h (g (f x))) @ E { r => P r }`, the contract chosen in `wp_apply` determines how much to do.

| Chosen contract covers | Remaining goal on result `y` |
|---|---|
| `f x` | `WP (h (g y)) @ E { r => P r }` |
| `g (f x)` | `WP (h y) @ E { r => P r }` |
| `h (g (f x))` | `P y` |

A contract for `g x` cannot skip the computation of `f x`. The language supplies [evaluation frames](../Noel/Program/Context.lean) identifying where execution can proceed. Carol tries the innermost such position first, works outward, and finally tries the whole program. Unsuccessful attempts restore the original resources. The [tests](../Tests/Focus.lean) also reject a conditional branch and a forked child as positions in the parent.

When a precondition is a named bundle of resources, `wp_apply` first tries to frame it as a unit. If that fails, it can open a transparent `abbrev` such as the [slot handle](../Examples/HeapLang/Once/Client.lean). It can follow successive abbreviations after selecting an entry, as in `wp_apply IH $$ %(Request.job n) using [HP] as v ⟨%hv,HP⟩`. It accepts a complete package defined with `def` but will leave that definition folded when searching for inputs. [Bundle tests](../Tests/Carol.lean) cover both cases. The search uses only the named spatial hypotheses and the persistent context. A failed search reports the contract, selected inputs and original goal.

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

A `TOTAL` triple boxes the wand into TWP in the same way. To capture a spatial resource for a single call, write `P -∗ WP e { v => Q v }` directly and keep it in the spatial context. The [one-shot test](../Tests/Carol.lean) checks that the call consumes the wand.

The triple is an assertion that can be passed to a client. Prefix it with `⊢` to state a Lean proposition about its validity. For example, this proof packages an implementation theorem as a contract with the same mask.

```lean
import Noel
open Noel.Carol Noel.Carol.Local Jingle.Std

variable [c : Logic] (P : Assertion) (e : Expr) (E : CoPset) (Q : Val → Assertion)

example (h : P ⊢ WP e @ E { v => Q v }) : ⊢ { P } e @ E { v => Q v } := by
  istart
  imodintro
  iintro HP
  iapply h
  iexact HP
```

A reusable total contract can be applied twice under a fixed mask. The same tactic handles both calls.

```lean
import Noel
open Noel.Carol Noel.Carol.Local Jingle.Std

variable [c : Logic] (E : CoPset) (P : Val → Assertion)

abbrev TotalStep (f : Val → Expr) : Assertion :=
  ∀ x, TOTAL { P x } (f x) @ E { y => P y }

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

The [context rules](../Noel/Program/Rules.lean) for nested WP and TWP use checked bind theorems for both fixed points. The [program environment](ModularLibraries.md#uniform-partial-correctness) preserves the same goal and hypothesis display inside a recursive proof.

## Logically atomic contracts

The [counter](../Examples/HeapLang/Atomic/Interface.lean) exports `⊢ ATOMIC ⟨ n => value a n ⟩ (inc a) @ D ⟨ value a (n+1) | .nat (n+1) ⟩`. The binder `n` scopes over both assertions and the return value. Use `⟨ k => post n k | result n k ⟩` when the operation chooses a second abstract value at commit.

An atomic triple has a spatial use. The [client proof](../Tests/HeapLang/Atomic.lean) consumes it with `iapply Hspec` and supplies one atomic update. A library theorem proving its validity can be instantiated again. The single mask reserves `D` for the implementation. The [two-mask form](LogicalAtomicity.md#atomic-contracts-as-assertions) names the outer and inner masks directly.

## Opening an invariant at an atomic operation

Use `imod` directly in a WP or TWP goal for an update that preserves the current mask. This works under recursive hypotheses too. The language can register `Language.Atomic` once for each primitive that returns a value in every physical successor. In a closed program proof `iinv` can then reduce the mask for the duration of such an operation. The proof must justify inclusion of the namespace in the current mask.

Here is a [checked example](../Tests/Atomic.lean) using a concrete heap read. `a ↦ n` gives exclusive ownership of the value `n` at address `a`. The tactic `iinv` opens the invariant. The postcondition gains a resource obligation to restore the word.

```lean
import Noel.HeapLang
open Noel Noel.HeapLang Noel.Carol Jingle.Std
open scoped Noel.Carol.Local

variable [m : Model] [p : Program]

example (N : Namespace) (a n : Val) (E : CoPset) (h : nclose N ⊆ E) :
    closed (world p.code) => inv N (a ↦ n) ⊢ WP (Expr.load a) @ E { v => ⌜v = n⌝ } := by
  wp_closed
  iintro #Hi
  iinv Hi with Hw
  wp_load Hw
  isplitr []
  · iexact Hw
  ipureintro
  rfl
```

Immediately after `iinv` the proof mode shows

```text
□Hi : inv N (a ↦ n)
∗Hw : a ↦ n
⊢ WP (Expr.load a) @ (E \ ↑N) { v => a ↦ n ∗ ⌜v = n⌝ }
```

For more control, give a name to the closing wand. In [the total version](../Tests/Atomic.lean), `iinv Hi with Hw Hclose` at full mask produces

```text
□Hi : inv N (a ↦ n)
∗Hw : a ↦ n
∗Hclose : a ↦ n ={⊤ \ ↑N,⊤}=∗ emp
⊢ TWP (Expr.load a) @ (⊤ \ ↑N) { v => |={⊤ \ ↑N,⊤}=> ⌜v = n⌝ }
```

After the load, `imod Hclose $$ Hw with _` returns the word and restores the mask. `imodintro` leaves the desired equality. The total load rule also applies to a safety goal. For multi-step library operations, [logical atomicity](LogicalAtomicity.md) uses a separate update that supports abort and commit.

An arbitrary local recursive assumption may claim an atomic operation without proving its step. Open the invariant in the completed primitive proof. Apply the resulting specification to a recursive body using `wp_apply`.

## Supplying the environment

Use `[c : Logic]` if the language itself is abstract. This supplies the BI, basic and masked updates, their interaction, weakening, and the laws for boxes over quantifiers. For example, `iintro #H` can retain an entire family of triples, and `imod` can use a basic update in a WP proof.

A library abstract in the assertion type `A` can request `[AssertionLogic A]` once. [Carol](../Noel/Carol/Logic.lean) collects the individual instances exported by a concrete model. It does not supply a missing proof. The [regression tests](../Tests/Notation.lean) check that an arbitrary BI cannot silently acquire these laws.

When a library already knows its language and world `w`, declare `variable [LogicFor w]`. This is an ordinary instance parameter. The proof can immediately use the named premises and Carol tactics.

```lean
import Noel
open Noel Noel.Carol Jingle.Std
open scoped Noel.Carol.Local

variable {L : Language} {A : Type} [AssertionLogic A]
variable (w : World L A)

section
variable [LogicFor w]

abbrev Callback (e : L.Expr) (P : A) (E : CoPset) : A :=
  { P } e @ E { P }

theorem applyCallback (e : L.Expr) (P : A) (E : CoPset) :
    Callback w e P E ∗ P ⊢ WP e @ E { P } := by
  iintro ⟨#Hf, HP⟩
  wp_apply Hf using [HP] as v HP
  iexact HP

example (e : L.Expr) (P : A) (h : P ⊢ WP e { P }) : ⊢ { P } e { P } := by
  istart
  imodintro
  iintro HP
  iapply h
  iexact HP

example (e : L.Expr) (P : A) :
    (closed w => WP e { P }) ⊢ WP e { P } := by
  iintro H
  wp_apply H using [] as v HP
  iexact HP
end

example (e : L.Expr) (P : A) :
    closed w => Callback w e P ⊤ ∗ P ⊢ WP e { P } := by
  wp_closed
  exact applyCallback w e P ⊤
```

The same instance scopes over premises before the colon and the conclusion. Lean carries it into the proof. If the assumptions arise from recursion, a callback can use them. In the last open example only the premise is closed. [Carol keeps that choice visible](../Tests/Display.lean). A completed WP can enter a local proof by `Hypotheses.known`. [Scope tests](../Tests/Hypotheses.lean) reject export in the other direction. TWP always describes strong termination in the underlying world.

### Comparing two worlds

Most proofs have one environment. Two environments may coexist in the same declaration. A predicate that names its world, such as `Callback w e P E`, can select the unique instance for that world. For a bare WP, TWP or triple, choose one locally. This example describes both sides of a comparison without assuming a refinement theorem.

```lean
import Noel
open Noel Noel.Carol
open scoped Noel.Carol.Local

variable {L : Language} {A : Type} [AssertionLogic A]
variable (w u : World L A)

abbrev Returns [h : LogicFor w] (e : L.Expr) (P : A) : A := WP e { P }

example [a : LogicFor w] [b : LogicFor u] (e : L.Expr) (P : A) :
    (Returns w e P, Returns u e P) =
    ((letI := a; WP e { P }), (letI := b; WP e { P })) := rfl

example [a : LogicFor w] [b : LogicFor w] (e : L.Expr) (P : A) :
    (Returns w (h := a) e P, Returns w (h := b) e P) =
    ((letI := a; Returns w e P), (letI := b; Returns w e P)) := rfl
```

A local selection ends with its term. Write `closed u => WP e { P }` for a completed interpretation. When two instances have the same world, naming the world leaves the assumptions ambiguous. Use a local `letI` or pass the instance to the predicate. An underscore in an instance position of an `@` application asks Lean to choose again.

Lean also treats an ordinary parameter `(b : LogicFor u)` as a local instance. To keep the other assumptions as ordinary data, use `σ : Canon.Hypotheses u`. In code that mixes packed and indexed environments, an existing packed instance can take precedence over a newer indexed one. You can select the packed view explicitly with `letI := Local.ambient (h := a)`. For raw assumptions use `Local.ofWorld u σ`.

The [printer](../Noel/Carol/Display.lean) checks whether omitting a choice would recover the same environment. In the [proof-mode test](../Tests/Modularity/Environment.lean), the hypotheses display `letI := a; callback w e P` and `letI := b; callback w e P`. Only the second can discharge a goal under `b`. The short binding also works for WP and triples. The printer keeps the packed form when the short binding would change the interpretation.

[How Carol checks a choice](Design.md#checking-the-program-environment) explains what Lean can infer from types, what the scoped check adds and where it stops.

**When do I use `closed`?** Use it for a particular completed premise or a result that needs the physical WP, such as a primitive proof that opens an invariant. If the entire statement is closed, `wp_closed` brings its interpretation into a tactic proof. A direct proof term needs no tactic. The [recursive rules](../Noel/Carol/Recursion.lean) accept a body with `[LogicFor w]` and return a completed theorem.

### Sharing an environment across definitions

The [HeapLang model](../Noel/HeapLang/Model.lean) uses a model for the resource layout and a program for the code table. Both determine the world, so callers can omit it. Here `RunLoaded` says that reading a callback that always returns zero suffices to dispatch a call returning zero.

```lean
import Examples.HeapLang.Landin.Interface
open Noel Noel.HeapLang Noel.HeapLang.Landin Noel.Carol
open scoped Noel.Carol.Local

variable [m : Model] [p : Program] [LogicFor (world p.code)]

abbrev RunLoaded (a : Val) (n : Nat) : PropH :=
  { WP (Expr.load a) { f => ReturnsZero f } } (dispatch a n) { v => ⌜v = 0⌝ }

theorem runLoaded (a : Val) (n : Nat) : ⊢ RunLoaded a n := by
  unfold RunLoaded
  istart
  imodintro
  iintro Hread
  iapply (applyLoaded a n)
  iexact Hread
```

The two views work together through ordinary calls. A bare world supplies no default, and conflicting choices [fail during elaboration](../Tests/Modularity/Uniform.lean). When passing an entire provider to a future recursive group, quantify over its instance in the [provider interface](ModularLibraries.md#uniform-partial-correctness).

Use `open scoped Noel.Carol.Local` when the language already provides concrete names such as `Expr` and `PropH`. In generic examples, `Assertion` is the local carrier. Inside `namespace Noel` write `Local.Assertion` to distinguish it from the model constructor `Noel.Assertion R`.

### Closing a recursive proof

For a recursive family, `recursive_spec` checks the physical entry step and accepts the library body directly. See [map](../Examples/Map/Client.lean) and [Landin's knot](../Examples/HeapLang/Landin.lean). For a single entry, [the spin loop](../Examples/HeapLang/SpinLock.lean) and [the CAS retry](../Noel/HeapLang/Modify.lean) use `loop_spec`. Their induction hypothesis is one boxed triple. Use `iapply IH` without producing a dummy argument. `imod` performs same-mask updates directly. Ordinary clients call uniform theorems directly. Instance resolution supplies the hypotheses of the current recursive group.

## How Lean chooses a reading

`□`, `∗`, `-∗` and `⌜…⌝` enter assertion syntax in the local scope. The contents of preconditions, postconditions and entailments are assertions too. Write `: Assertion` or a transparent alias for the active carrier, such as `: PropH`, on a definition whose outermost connective has a Lean meaning, such as `∀`, `→`, `∧` or `∨`. A Lean proposition inside `⌜…⌝` retains its usual meaning. For example, `⌜result v⌝ ∗ receipt γ i` combines a pure bound with the worker's receipt.

Write `inv N (P ∗ □ Q)`, `saved k (P ∧ □ Q)` or `Storable (P ∨ Q) P` directly. The [storage display tests](../Tests/Storage.lean) check these application forms. A mask-changing update `|={E,F}=> P` can appear as an assertion. Within an assertion argument `P ={E,F}=∗ Q` means `P -∗ |={E,F}=> Q`. As a standalone proposition it means `⊢ P ={E,F}=∗ Q`.

A definition that mentions resources alone needs no program environment. A known result type carrying Noel's BI lets the same notation work in a resource library.

```lean
import Noel
open Noel Noel.Carol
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
| `WP`, `TWP`, triples, `TOTAL`, `ATOMIC`, masks, result binders, `closed` | [Notation](../Noel/Carol/Notation.lean) |
| `Logic`, `LogicFor`, `ofWorld`, `Val`, `Expr`, `Assertion`, environment selection | [Logic](../Noel/Carol/Logic.lean) |
| Calls and composition in a program position | [Application](../Noel/Carol/Application.lean) |
| Proof state and nested calls | [Display](../Noel/Carol/Display.lean) |
| Finding the next evaluation position | [Focus](../Noel/Carol/Focus.lean) |
| `wp_apply`, `wp_ret` and `wp_closed` | [Tactics](../Noel/Carol/Tactics.lean) |
| `imod` and `iinv` in program goals | [Updates](../Noel/Carol/Updates.lean) |
| `InG`, `own` display and proof-mode instances for invariants | [Storage](../Noel/Carol/Storage.lean) |
| `recursive_spec` and `loop_spec` | [Recursion](../Noel/Carol/Recursion.lean) |
| BI operations, laws and extensionality | [Noel's exports and complete order](../Noel/Core/BI/Base.lean) and [Jingle's BI library](https://github.com/Wybxc/Jingle/tree/main/Jingle/BI) |

[Scope tests](../Tests/Notation.lean) and [proof-state snapshots](../Tests/ExperimentDisplay.lean) run with `lake test`. Each complete example in this guide can be tried in its own Lean file.
