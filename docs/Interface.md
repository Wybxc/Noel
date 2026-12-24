# One assertion language for Noel

A useful test of a logic is how far an author can carry the same assertion. Write a resource predicate once. Pass it to a callback, give it a name, put it inside an invariant, and read it back while proving a recursive client. At every use site the variable still has the same type.

## A complete example

A registry holds the name of a callback's precondition `P` and a reusable contract `X`. The caller must supply the actual `P` to invoke the callback. Here `X` may mention the very function whose body we are verifying.

```lean
import Noel

namespace Service
open Noel Noel.Ghost Noel.Carol Jingle.Std Jingle.BI
open scoped Noel.Carol.Local

inductive Key

variable {s : Signature} [InG s Key (Saved Unit)]
variable (N : Namespace) (k : Name Key) (P X : iProp s)

abbrev record : iProp s := inv N (saved k P ∗ □ X)

theorem register : saved k P ∗ □ X ⊢ |={⊤}=> record N k P X :=
  inv_alloc ⊤ N (saved k P ∗ □ X)

theorem read : record N k P X ⊢ |={⊤}=> saved k P ∗ □ X := by
  iintro Hr
  iinv Hr with ⟨#Hk,#HX⟩ Hclose
  imod Hclose $$ [] with _
  · iframe #
  imodintro
  iframe #

end Service
```

The [callback registry](../Examples/Directory/Registry.lean) uses the same pattern with a concrete namespace. The declaration of `record` contains no storage evidence. The first line of `read` names the handle. The next line opens the invariant, splits the body and marks the two reusable facts. `Hclose` is spatial. The final two frames restore the body and return its reusable facts. If the body also contained an exclusive resource, the same script could not both restore it and return it.

[The directory client](../Examples/Directory/Client.lean) and [the slot client](../Examples/HeapLang/Once/Slot.lean) are more abstract. They share the [naming law](../Noel/Ghost/Naming.lean) and can be compiled without importing the model. This is a difference in the laws available to a proof. Both clients still use ordinary assertions and the same proof commands.

## Reading an Iris proof as a Noel proof

The comparison uses Rocq Iris for the design of the public operations and [Jingle](https://github.com/Wybxc/Jingle/blob/main/Jingle/ProofMode/Classes.lean) for the actual proof-mode classes. Jingle adapts these classes from [Iris-Lean](https://github.com/leanprover-community/iris-lean). It compares workflows. It does not establish a sound translation between logics.

| Task | Iris reference | Noel spelling | Condition that still matters |
|---|---|---|---|
| Choose resources | [`inG Σ A` and `own γ a`](https://plv.mpi-sws.org/coqdoc/iris/iris.base_logic.lib.own.html) | `[InG s Role M]` and `own γ a` | The role lets equal carriers denote independent banks. The surrounding `iProp s` fixes the layout. |
| Allocate and update | [`own_alloc` and `own_update`](https://plv.mpi-sws.org/coqdoc/iris/iris.base_logic.lib.own.html) | `imod (own_alloc …)`, `own_update` | Supply validity or a frame-preserving update. A fresh name never charges the caller for unknown frames. |
| Protect a body | [`inv N P` and opening](https://plv.mpi-sws.org/coqdoc/iris/iris.base_logic.lib.invariants.html) | `inv N P`, `inv_alloc`, [`iinv Hr with H` or `iinv Hr with H Hclose`](Carol.md#opening-an-invariant-at-an-atomic-operation) | The mask must include the namespace. The chosen representation survives every close. Noel returns the body without a later. |
| Name a proposition | [Saved propositions and predicates](https://plv.mpi-sws.org/coqdoc/iris/iris.base_logic.lib.saved_prop.html) | `saved γ P`, `savedPred γ Φ`, `saved_agree` | These are persistent agreement receipts. Iris also exposes fractions and guarded agreement. Noel requires exact representability on publication. |
| State a program contract | [WP and triple notation](https://plv.mpi-sws.org/coqdoc/iris/iris.bi.weakestpre.html) | `WP e @ E { v => Q v }`, `{ P } e @ E { v => Q v }` | Noel uses a boxed wand into WP. The Iris continuation-style triple also binds a result pattern and a continuation. For a one-shot contract in Noel write `P -∗ WP e { v => Q v }`. |
| Focus a call | [HeapLang proof mode](https://plv.mpi-sws.org/coqdoc/iris/iris.heap_lang.proofmode.html) and [generic bind](https://plv.mpi-sws.org/coqdoc/iris/iris.program_logic.weakestpre.html) | `wp_apply Hf using [Hx] as y Hy` | The language supplies certified evaluation positions. Unrelated spatial hypotheses stay framed. |
| Prove a recursive lock | [Spin lock, including `iLöb` and `iInv`](https://plv.mpi-sws.org/coqdoc/iris/iris.heap_lang.lib.spin_lock.html) | [`spinBody` and `acquire`](../Examples/HeapLang/SpinLock.lean) | The instance `[LogicFor w]` shares the caller’s assumptions between the recursive call and the loop body. A physical entry step justifies each recursive use. There is no general Löb rule. |

For total correctness use `TWP e { v => Q v }` or `TOTAL { P } e { v => Q v }`. The [machine](../Noel/HeapLang/PrimitiveLaws.lean) proves a single total specification for each read, write and CAS. `wp_apply` accepts each one in either kind of goal. In the [lock proof](../Examples/HeapLang/SpinLock.lean) a single attempt terminates and a series of attempts may run forever. A safety proof by a productive cycle does not justify termination. A proof of total correctness must account for every spawned thread. [The roadmap](Roadmap.md) states the execution guarantees separately.

## Three checks on one assertion

Fix an assertion type and a language. Write `H ; P ⊢ WP e { v => Q v }` for a proof that may use a family `H` of pending contracts. Quantifying over `H` lets a library use the same callback law in a completed proof and in a recursive body. The program, its input and its postcondition still have their ordinary types. There are three places to check evidence.

1. **When the resource changes**, prove that every compatible frame remains compatible. An assertion argument is another input to the resource operation. A law that keeps that input unchanged can reuse the old ownership.
2. **When the assertion is published**, justify how another client will recover its meaning. An invariant requires a reusable conversion chosen at installation. Agreement on an assertion requires a fixed representation. Opening or comparing existing handles uses the evidence they already contain.
3. **When pending contracts escape a proof**, justify each recursive use by a physical transition and close the entire family. A stored hypothesis is still a hypothesis. Opening an invariant or allocating a name never pays for this transition.

Each check happens at a different point in a proof. For example, the job slot owns a linear task, shares its name and permits callback reentry. Copying the name cannot duplicate the task. Successfully exchanging the task cannot validate an unchecked recursive contract. The same assertion language is sufficient for all three checks.

## Decisions about the level of abstraction

| Candidate overlap | Decision | Reason and a check |
|---|---|---|
| Plain ownership and assertion-valued resources | One declaration, one `InG` and one `own` | An ordinary algebra has no assertion arguments. [Membership commutes with interpretation](../Noel/Ghost/Signature.lean) for every path. |
| A descriptor syntax compiled to another storage syntax | One positive grammar with extensible atoms | The [table rules](../Noel/Vault/Update.lean) quantify over any interpreted code type. [A new two-argument operation](../Examples/Directory/Transition.lean) needs no compiler pass. |
| A dedicated saved table and a bank for agreement | One [agreement bank](../Noel/Ghost/Agreement.lean) | Single propositions specialize predicates to a singleton input. [Nested publication](../Tests/Modularity/Reorder.lean) survives a layout change. |
| Exact representation, allocation-time storage, persistent conversion | One [support-dependent judgment](../Noel/Vault/Representation.lean) | `Storable P H` asks what information `H` suffices to choose a reusable conversion for `P`. At `emp` this recovers exact representation. The same [composition rules](../Noel/Vault/Storage.lean) handle initial states with resources. |
| Resource membership and algebra embeddings | Derive the embedding on selection | [Resource transport](../Noel/Ghost/Transport.lean) also has an independent adjunction between different carriers. Client proofs never need to build its paths. |
| Open and closed program judgments | Use `[LogicFor w]` for ordinary libraries. Select completed WP for a law or an individual premise with `closed w => …` | [Conservativity](../Noel/Canon/Soundness.lean) gives equality with WP for every query once a group is productive. [Negative tests](../Tests/Modularity/Uniform.lean) prevent unguarded export and unfolding. |
| Ordinary and parameterized program rules | Derive [the latter](../Noel/Program/Lifting.lean) by applying the former to each input | Both extrema preserve input-dependent frames and varying evaluation contexts. [Tests](../Tests/Lifting.lean) also rule out a frame chosen by the result. |
| Scalar and indexed updates | Lift one masked update pointwise | [Swapping two branches](../Tests/Updates.lean) agrees with changing the pool in the family BI. No second update dictionary is required. |
| BI in semantic proofs and in the proof mode | One set of operations and laws from Jingle | [Name checks](../Tests/BI.lean) verify the shared declarations. [The dependency test](../Tests/Boundary.lean) checks use of the laws independently of the proof engine. |
| Storage and cyclic reasoning | Share the assertion type, keep their checks independent | [The slot](../Examples/HeapLang/Once/Store.lean) can transfer a payload after one CAS. Only [the body proof](../Examples/HeapLang/Once/Client.lean) can justify a recursive callback. A name alone implies neither fact. |

### How far one level reaches

A program author works with predicates and triples. A library author works with the same objects. The extra information at the library boundary records what a client must provide. For example, a lock takes any predicate `P`. Its constructor needs the ability to install the initial state. Acquire and release only need the handle. A callback client can put a triple inside `P` without describing its representation.

Give the library section an instance `[LogicFor w]`. A [map provider](../Examples/Map/Interface.lean) passes its contract across a module boundary as a proposition quantified over that instance. Its [recursive caller](../Examples/Map/Client.lean) writes `map_spec Expr.copy id R xs`. [Completed clients](../Tests/Once.lean) use the same calling convention. A world alone supplies no default. A completed *conclusion* can enter a local proof. Converting a pending *input* to a completed one could export an unchecked assumption. [The negative transport test](../Tests/Modularity/Fiber.lean) makes this distinction precise.

Only a model author describes a new resource algebra or an assertion-valued operation. A language implementer supplies the transition relation and any certified evaluation positions. Those tasks have different proof obligations from using the resulting predicates. Neither adds arguments to `WP` or to `wp_apply`.

### Ordinary and higher-order resources together

[The mixed resource test](../Tests/Ownership.lean) uses a fragment of a ghost ledger and a counter. The counter keeps a named assertion `P` while its value changes. This is the actual goal after the two resources enter the proof.

```text
∗Hword : own γ (view 1)
∗Hcounter : own k i fun x => P
⊢ |={⊤}=> own γ (view 1) ∗ own k j fun x => P
```

The client applies `imod (advance k P i j) $$ Hcounter with Hcounter`, introduces the update and frames both resources. The library proves `advance` once, for any layout containing its role. The [implementation](../Noel/Ghost/Ownership.lean) derives the ordinary word update from the same rule. A [regression check](../Tests/Modularity/Integration.lean) inspects the signatures users see and separately checks that the two proofs actually share this rule.

### A limit that a user may encounter

`Storable P` abbreviates `Storable P emp`. For a generic holder, `Storable P P` may be enough to create an invariant. In particular `own γ x ∗ □ WP e { v => Q v }` can be installed with that payload in hand. An exact code for this arbitrary WP cannot be inferred. There is no automatic fresh agreement name for it either. To export such a callback, name the representable input and pair its receipt with the boxed contract, as in the example above. This is an observable limit on library design.

Agreement says that two receipts at the same name identify equal semantic assertions. It cannot create the named resource. The [winning worker](../Examples/HeapLang/Once.lean) gets its actual input from a successful CAS. Two successful receipts for the same job would entail two full shares of its private data cell. A successful unit result is wrapped in a singleton node.

### Replacing a stored callback

Suppose an invariant holds a resource `R` and a contract for some program `e n`. On the next visit a client may want to change `n`. How much must the initializer know?

The following proof gives the initializer a choice for **every** index. The universal quantifier describes what can be established with the same resource. It does not ask for infinitely many copies of `R`. Lean infers both the initial assertion and the body of the invariant from the goal.

```lean
import Noel
open Noel Noel.Carol Jingle.BI Jingle.Std
open scoped Noel.Carol.Local

variable {s : Ghost.Signature} {L : Language} (w : World L (iProp s))

/-- The initializer has a contract for every allowed replacement. -/
theorem installFamily (E : CoPset) (N : Namespace) (R : iProp s) [Storable R R]
    (e : Nat → L.Expr) (P : Nat → iProp s) (first : Nat) [LogicFor w] :
    (∀ n : Nat, R ∗ □ WP (e n) { P n }) ⊢
      |={E}=> inv N (∃ n : Nat, R ∗ □ WP (e n) { P n }) := by
  apply inv_alloc_from
  iintro H
  iexists first
  iapply H

/-- The original linear resource is required again, even when changing the index. -/
theorem replaceFamily [LogicFor w]
    (N : Namespace) (R : iProp s) (e : Nat → L.Expr) (P : Nat → iProp s)
    (next : Nat) :
    inv N (∃ n : Nat, R ∗ □ WP (e n) { P n }) ∗ □ WP (e next) { P next } ⊢
      |={⊤}=> ∃ n : Nat, □ WP (e n) { P n } := by
  iintro ⟨#Hi,#Hnew⟩
  iinv Hi with ⟨%old,HR,#Hold⟩ Hclose
  imod Hclose $$ [HR] with _
  · iexists next
    iframe ∗ #
  imodintro
  iexists old
  iexact Hold
```

The client opening the invariant can return a different contract. It must still return `R`. The [negative tests](../Tests/Storage.lean) try to close without it and try to justify the whole family from one observed witness. Both attempts fail. The contract still uses the caller's program assumptions after replacement. This example proves a logical protocol. A physical reference would also need a verified load or store.

### A proof state as an interface test

After acquiring the lock, [Carol prints](../Tests/ExperimentDisplay.lean) the caller's predicate, the ticket and the callback.

```text
□HL : isLock a (payload P f)
∗Ht : locked a
∗HR : P
□Hf : { P } f { P }
⊢ WP (f.seq fun x => Expr.store a 0) { emp }
```

The next command is `wp_apply Hf using [HR] as x HR`. It neither opens the storage representation nor supplies a recursive proof object. [The checked lock client](../Examples/HeapLang/Lock.lean) shows the rest of the proof.
