# Logically atomic operations

A client sees one state transition. An implementation can sample the state, lose a race and start over. The client supplies its current state at the successful operation, so a sample never needs to stay valid across an intervening thread step.

## Using a specification

The [public interface](../Examples/HeapLang/Atomic/Interface.lean) hides the representation of a stack. An owner who pushes a value and immediately pops it gets the original stack back. Even a stored unit value comes back as a singleton. An unwrapped unit denotes an empty stack.

```lean
import Examples.HeapLang.Atomic.Stack
open Noel Noel.HeapLang Noel.Carol Jingle.BI
open scoped Noel.Carol.Local

variable [m : Model] [p : Program] (s : Stack p.code)

example (a x : Val) (xs : List Val) :
    closed (world p.code) => s.contents a xs ⊢
      WP (Expr.seq (s.push a x) fun _ => s.pop a)
        { r => ⌜r = .node [x]⌝ ∗ s.contents a xs } :=
  s.roundtrip a x xs
```

The client proof uses `s.push_spec` and `s.pop_spec` through `Atomic.Triple.sequential`. Given ownership of the abstract state, the only remaining proof obligation describes the continuation after the transition. With a shared object, another thread may pop the value between these calls. The [concurrent client](../Examples/HeapLang/Atomic/Stack.lean) starts from an empty stack and races one push against one pop. The result is either empty or exactly the value the other thread pushed.

## Atomic contracts as assertions

Consider the [counter specification](../Examples/HeapLang/Atomic/Interface.lean).

```lean
ATOMIC ⟨ n => value a n ⟩ (inc a) @ D ⟨ value a (n+1) | .nat (n+1) ⟩
```

The abstract pre-state `n` is available on both sides of the bar. The client learns that the operation returned the new count. For a post-state chosen by the implementation, use `⟨ k => β n k | result n k ⟩`. The short form takes the second witness to be a unit value.

For each final postcondition `Q`, the [definition](../Noel/Program/Atomic.lean) is a separating implication from an atomic update to the completed WP with postcondition `Q`. An update supplies `α x` and makes a commitment to accept `β x y` in exchange for `Q (result x y)`. The implementation may also return `α x` and retry. The [proof-mode test](../Tests/HeapLang/Atomic.lean) uses the contract as a spatial hypothesis. A library exports its validity as `⊢ ATOMIC …`. By `Triple.valid_iff` this amounts to proving the update-to-WP entailment for every `Q`.

The mask syntax determines which permissions are available during the call.

* With `@ D`, the implementation reserves `D`. The client opens from `⊤ \ D` to `∅`. The operation runs at `⊤`.
* With `@ E, F`, the client opens from `E` to `F`. The operation runs at `E`.

`Triple.reserve D` converts a proof at `@ ⊤, D` to a proof at `@ D`. It frames the reserved permissions around the client's opening and both ways of closing it. This is a derived implication. Simply erasing the outer mask would change the update.

## Sharing an object

Use [`Triple.invariant`](../Noel/Carol/Atomic.lean) for an invariant of the form `∃ z, α (view z) ∗ R z`. The namespace must satisfy `↑N ⊆ E` and the inner mask must satisfy `F ⊆ E ∖ ↑N`. The rule uses `Triple.weakenInner` to set aside any remaining permissions. The client keeps private ownership `C` until commit. For each possible `z` and `y`, show that `β (view z) y ∗ R z ∗ C` permits a same-mask update at `E ∖ ↑N` restoring the invariant body and proving the requested postcondition. The rule supplies all retries.

* The stack chooses `view n = List.replicate n x`. The client stores a natural number as its witness and can use the interface for arbitrary lists. No encoding of arbitrary lists as formula syntax is needed.
* The [counter](../Examples/HeapLang/Atomic/Counter.lean) uses the identity view on natural numbers. A separate ghost map indexed by `Bool` records two contributions. Each worker owns one fragment with value zero. Commit changes just its entry to one and returns a receipt. The rule restores the unspent fragment on every retry. The main result lies in {1, 2}. The fork has no join.

For other protocols, `Triple.apply` accepts an arbitrary resource and an opening proof. It places no representability requirement on that resource. Allocating a concrete invariant still requires `Storable` for its body.

## Implementing an operation

[`Atomic.update`](../Noel/Program/Atomic.lean) is a greatest fixed point in the assertion lattice. Its body offers a linear choice. Abort returns the original state and recovers the update. Commit returns a new state and establishes the client's continuation. Both paths restore the outer mask. Coinduction justifies repeatable access. [Canon](../Noel/Canon/Soundness.lean) separately justifies recursive execution through a physical call step.

The [generic CAS loop](../Noel/HeapLang/Modify.lean) has three proof obligations.

1. Reading opens the update and always aborts. The sample may already be stale.
2. Compare-exchange opens the update again. The current encoded value determines whether the operation commits or aborts. It can differ from the earlier sample.
3. The retry branch calls the operation again. The checked code equation fixes the captured environment, including the argument of a stack push.

Inside a completed primitive WP or TWP, `imod H with ⟨%x,Ha,Hclose⟩` requests physical atomicity for this instruction. Use `icases Hclose with ⟨Habort,-⟩` or `icases Hclose with ⟨-,Hcommit⟩`. The [negative tests](../Tests/HeapLang/Atomic.lean) cover taking both continuations, using the wrong ticket and opening in an unchecked recursive judgment.

## Scope

The [provider](../Examples/HeapLang/Atomic/Provider.lean) uses structural CAS on immutable lists inside a single heap value. This avoids memory reclamation and makes no claim about constant-time comparison, linked nodes or address reuse in a pointer-based stack. [Both safety results](../Examples/HeapLang/Atomic.lean) quantify over every finite initial heap. They establish partial correctness. A separate history semantics would be needed for a general linearizability theorem, and the retry loop has no termination or fairness guarantee.
