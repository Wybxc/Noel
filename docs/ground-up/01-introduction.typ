#import "layout.typ": *
#import "symbols.typ": *

= Introduction <intro>

A worker claims a closure by winning a compare-and-swap. The instruction returns the closure that occupied the shared slot. To invoke it, the worker may also need exclusive access to data at an entirely different address.

Suppose the closure reads a private cell. Its Hoare triple @hoare can require ownership of that cell while leaving the rest of the heap unspecified @sl. A shared invariant @csl transfers this ownership to whichever worker claims the job. While the job waits, the invariant owns both cells. The winner restores the invariant with just the empty slot and keeps the private cell for the call.

The worker should also be able to run a closure that traverses a tree or acquires a lock. When the producer chooses the precondition privately, the slot invariant and the closure's contract must agree on a hidden assertion. Recording the assertion directly in a resource would make the definition of resources depend on predicates over those very resources.

Now let the closure call the worker back. Even with a model of assertions in hand, we face a second circularity, this time in the proof. Verifying the worker requires a contract for the job it invokes, and proving the job's contract may in turn require the worker's.

Iris @iris uses the same notion of delay to address both problems. In a step-indexed model @stepindex, each assertion has a meaning at every finite depth. The assertion $later P$, read “later $P$”, holds unconditionally at depth zero. At depth $n+1$ it asks for $P$ at depth $n$. This makes a guarded recursive definition of the model possible. To interpret resources containing delayed assertions at depth $n+1$, it suffices to know those assertions through depth $n$ @iris[§§4–7]. The delay is visible to clients. In Iris 2.0, combining two claims about a proposition saved under one name gives an equivalence under $later$ @iris2[§4.3].

The same delay validates Löb induction. In proving $P$ we may assume $later P$. The weakest precondition in Iris places a later around the obligations following a physical step, so the induction hypothesis becomes usable after the step. The index belongs to the model. The source machine has no instruction that decrements it.

We cannot simply erase the later from this argument. Löb induction would then allow us to assume $P$ to prove $P$, even when $P$ is false.

In Noel we can decide what to store before we know what it means. Following Nola @nola, we give libraries a common language of well-founded formulas. We build resources that can hold these formulas. Only then do we interpret the formulas as predicates on resources.

A lock may protect a private cell together with a reusable callback contract. The creator can leave a copy of the contract in the handle for every client. Only the cell needs a formula in the registry. The job slot makes a stricter demand. Two parties must agree on the identity of a hidden assertion. We restrict naming to assertions that a formula denotes exactly, so agreement on the stored formulas yields immediate equality of the assertions.

In a recursive proof we can use a contract before we establish it. For the procedures we study, each call takes a physical step into a body that we check under the proposed contracts. A library whose theorem quantifies over the hypotheses can accept such a contract while it is still pending. Once every body passes its check, coinduction up to closure @byco discharges the whole group.

Ordinary proof rules must not hide a missing step. We show how sequencing, framing and logical updates preserve the one-step condition for coinduction, even when the continuation owns a private cell. Following Matsushita @matsushita[ch. 1], we take the greatest fixed point of one operational transformer for partial correctness and the least for total correctness. Our discharge argument applies to the former. Taking a step on every call still allows an infinite computation.

The Lean development @noel brings these arguments together in the reentrant worker. A compare-and-swap loop illustrates a further distinction. Both Iris @ia and Noel use a greatest fixed point to restore a client's atomic update after a failed attempt. Justifying the recursive call that tries again takes a separate proof about execution.

We assume familiarity with separating conjunction, the magic wand, and small-step semantics. @notation collects the notation, @declarations locates the Lean proofs, and @supporting gives the remaining derivations.
