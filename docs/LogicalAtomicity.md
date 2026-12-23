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

## Sharing an object

An `Atomic.Triple w E F e α β result` specifies pre-state ownership `α x`, post-state ownership `β x y` and return value `result x y`. The implementation works for every final postcondition. The client offers an update with outer mask `E` and inner mask `F`.

Use [`Triple.invariant`](../Noel/Carol/Atomic.lean) for an invariant of the form `∃ z, α (view z) ∗ R z`. Here `F = E ∖ ↑N`. The client keeps private ownership `C` until commit. For each possible `z` and `y`, show that `β (view z) y ∗ R z ∗ C` permits a same-mask update at `F` restoring the invariant body and proving the requested postcondition. The rule supplies all retries.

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
