#import "layout.typ": *
#import "symbols.typ": *

= Introduction <intro>

A worker claims a closure by winning a compare-and-swap. What did it acquire? The instruction returns the old contents of a shared cell. To call the closure, the worker may also need exclusive access to data at an entirely different address.

Suppose, for example, that the closure reads a private cell. Its Hoare triple @hoare can require ownership of that cell, leaving the rest of the heap unspecified @sl. The producer can use a shared invariant @csl to transfer that ownership. While the job is available, the invariant owns the private cell. Once the worker has removed the job, it can reestablish the invariant without returning the cell, since the slot is now empty.

The same worker ought to be able to run a closure that traverses a tree or acquires a lock. We would like the producer to choose the closure's precondition privately, and the closure to be free to call the worker in turn. Each of these requirements leads to a circularity.

*Constructing the model.* The slot and the closure's contract must agree on the hidden precondition. A natural way to express their agreement is to let a resource remember an assertion. Yet the assertion itself is a predicate on the very resources we are trying to define.

*Justifying the proof.* To verify the worker, we need a specification for the job it calls. If the job can reenter the worker, a proof of that specification may in turn rely on the worker's contract. Even with a model of assertions in hand, we still have to justify the inference that discharges the two assumptions.

Iris addresses both problems through guarded recursion. Its original combination of invariants and user-defined monoids @baseiris developed into the higher-order logic presented in _Iris from the Ground Up_ @iris. In the step-indexed model @stepindex, the meaning of an assertion depends on a depth of observation. The later modality $later P$ asks for $P$ at the preceding depth and holds unconditionally at depth zero. The same idea of a delay, familiar from modal recursion @modal and guarded models @guarded, supports the construction of the assertion space and the rule of Löb induction. That rule permits the assumption $later P$ in a proof of $P$. To use it for programs, one must relate the delay to execution. The index belongs to the model. The source machine has no instruction that decrements it.

In Noel we separate the construction of the model from the justification of recursive proofs. Both arguments use discrete resource algebras and ordinary predicates.

For storage, we build on Nola's use of formulas as parameters to ghost state @nola. We show how independently defined libraries can contribute resource operations to a well-founded formula language. An invariant stores a formula and provides its clients with a persistent means of converting between the formula's denotation and the assertion they use. The resources available at allocation can justify this conversion. We prove that when no such resources are needed, the assertion must be exactly the denotation of some formula. This distinction explains why an invariant can expose a callback contract even when the client has no way to encode that contract in full.

For programs, we take the greatest and least fixed points of a common one-step transformer, following Matsushita @matsushita[ch. 1]. These give partial and total correctness, respectively. The recursive proof rule for partial correctness builds on coinduction up to closure @byco. We specify the procedures at their entry points and derive the intermediate judgments by ordinary program rules. To justify this reasoning we prove that each rule preserves the ability to meet the next operational obligation, even when a continuation owns resources of its own. A library verified under arbitrary pending specifications can then be used in the proofs of its own callbacks.

The Lean development @noel brings these results together. In the job slot we can identify the precise point at which the worker owns the private cell, has closed the invariant, and can invoke a job whose contract is still a hypothesis. A second application, a compare-and-swap loop, illustrates why permission to retry an operation and justification for a recursive call require separate arguments.

We assume familiarity with separating conjunction, the magic wand and small-step semantics, and introduce the remaining operations as we use them. The examples illustrate the scope of the rules we derive. Whether Noel and Iris have the same expressive power remains open. @notation collects the notation, @declarations locates the proofs in Lean, and @supporting gives the supporting mathematical arguments.
