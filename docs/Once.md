# A concurrent slot for one reentrant job

Two consumers race to claim a closure. The closure can call a consumer again before it returns. Both consumers know the same public handle. Exactly one linear input is deposited when the slot is created.

The [program](../Examples/HeapLang/Once.lean) allocates a slot at `a` and a private data cell at `d`, then writes a closure that captures both addresses. Allocation picks fresh addresses on any initial finite heap.

```lean
def program (tag : Nat) (x v : Val) : Expr :=
  .seq (.alloc .unit) fun a =>
  .seq (.alloc v) fun d =>
  .seq (.store a (target tag a d)) fun _ => race tag a d x
```

The [public operation](../Examples/HeapLang/Once/Slot.lean) and the [recursive client](../Examples/HeapLang/Once/Client.lean) can be checked before choosing a resource layout. The [store](../Examples/HeapLang/Once/Store.lean) implements the protocol, and the [linker](../Examples/HeapLang/Linked.lean) supplies the two code labels.

## Calling the slot

A filled slot contains `f`. A successful CAS replaces it with `.unit`, then calls the observed closure with `x`. A failed CAS returns `.unit` without calling anything. A singleton wraps every successful result, including `.node [.unit]` when the job itself returns unit.

```lean
def tryRun (a f x : Val) : Expr :=
  .seq (.cas a f .unit) fun seen =>
    if seen = f then .seq (.call seen x) fun y => .ret (.node [y])
    else .ret .unit
```

The job package and the grant each hide an assertion. They share a key `k`. The provider uses [agreement on that key](../Noel/Ghost/Naming.lean) to prove that both hidden witnesses describe the same resource.

```lean
abbrev offer [c : Local.Logic] [Local.Calls c.lang]
    (names : Local.Assertion → Local.Assertion) (f : Local.Val)
    (Φ : Local.Val → Local.Val → Local.Assertion) : Local.Assertion :=
  ∃ P, □ names P ∗ □ ∀ n, { P } (f n) { v => Φ n v ∗ P }
```

```lean
abbrev grant {A : Type} [Noel.BI A] [Persistence A] (names : A → A) : A := ∃ P, names P ∗ P
```

The reusable callback requires `P` at each call. A name alone cannot discharge that precondition. After agreement identifies the two assertions, [Carol displays](../Tests/Once.lean) a spatial input and a reusable specification.

```text
□Hname : b.names k P
□Hjob : ∀ n, { P } (f n) { v => Φ n v ∗ P }
∗Hdata : P
⊢ WP (f n) { v => Φ n v }
```

The command `wp_apply Hjob using [Hdata] as v ⟨HΦ,Hdata⟩` transfers the data to the job and obtains it back. The [invocation proof](../Examples/HeapLang/Once/Offer.lean) packages the result with a grant. The caller can use the result without knowing how the resource was stored.

```lean
abbrev outcome (k : b.Key) (Φ : Val → A) (r : Val) : A :=
  ⌜r = .unit⌝ ∨ ∃ y, ⌜r = .node [y]⌝ ∗ Φ y ∗ grant (b.names k)
```

```lean
theorem tryRun_spec [LogicFor w] (Φ : Val → Val → A) (k : b.Key) (a f x : Val) :
    b.shared k a f ∗ offer (b.names k) f Φ ⊢
      WP (tryRun a f x) { r => outcome b k (Φ x) r }
```

## Why the three mechanisms matter

| Mechanism | Where the proof needs it |
|---|---|
| Resource composition | One heap bank provides both physical addresses. A separate saved-assertion bank gives a fresh receipt name. The linked input is `d ↦ v`. |
| Assertion storage | The full invariant branch owns `a ↦ f`, the receipt and the input. The empty branch owns `a ↦ Val.unit`. A successful CAS closes the invariant in the empty branch and takes the input. |
| Cyclic reasoning | The job and worker rely on each other's specifications. Each of their closure calls makes one physical entry step before its body may use the recursive contracts. |

The [worker and job](../Examples/HeapLang/Once/Client.lean) use one indexed recursive group. For a positive natural argument, the job calls itself on the predecessor and adds one to the result. At the base case it reads the private cell and calls the worker on the now-empty slot. That nested call cannot take the input twice. Closing the invariant **before** entering user code makes this reentrancy possible.

## Guarantees and evidence

* [`Linked.slot_safe`](../Examples/HeapLang/Linked.lean) proves safety of all reachable threads. On return the main result is either `.unit` or `.node [x]`. The theorem starts at any finite heap with no outstanding client premise.
* [`Once.atMostOne`](../Examples/HeapLang/Once.lean) proves a separate exclusion property. Two successful outcomes at the same key would give two full shares of the private cell. The theorem consumes two logical outcome receipts. It says nothing about termination or arbitrary traces.
* [The operational checks](Modularity.md#running-the-programs) exercise both winners and re-entry. They detect a read-only replacement for CAS that lets both consumers run the job. The [proof-mode tests](../Tests/Once.lean) also reject a mismatched key, a wrong callback or a missing input.

```lean
theorem atMostOne (ρ : Code) (k : Name Key) (d v : Val) (Φ Ψ : Val → PropH) (r s : Val) :
    □ saved k (d ↦ v) ∗ outcome (slot ρ) k Φ r ∗ outcome (slot ρ) k Ψ s ⊢
      ⌜r = .unit ∨ s = .unit⌝
```

For a program that runs the job slot alongside a lock, recursive map and self-reference, see [four libraries on one heap](HeapLang.md#four-libraries-on-one-heap).
