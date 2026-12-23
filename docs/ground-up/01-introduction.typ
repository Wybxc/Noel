#import "layout.typ": *
#import "symbols.typ": *

= Introduction <intro>

A worker claims a closure by winning a compare-and-swap. The instruction returns the closure that occupied the shared slot. To invoke it, the worker may also need exclusive access to data at an entirely different address.

Suppose, for example, that the closure reads a private cell. Its Hoare triple @hoare can require ownership of that cell while leaving the rest of the heap unspecified @sl. A shared invariant @csl lets the producer pass this ownership to whichever worker claims the job. While the job is available, the invariant owns both cells. Once the worker removes the job, it can restore the invariant by returning just the empty slot, keeping the private cell for the call.

The same worker ought to be able to run a closure that traverses a tree or acquires a lock. If we let the producer choose the precondition privately, the slot invariant and the closure's contract must agree on a hidden assertion. Recording that assertion directly in a resource leads to a circularity in the model, since assertions are themselves predicates on resources.

Now let the closure call the worker back. Even with a model of assertions in hand, we face a second circularity, this time in the proof. Verifying the worker requires a specification for the job it invokes, and the proof of the job's specification may in turn rely on the worker's contract.

In Iris @iris, guarded recursion in a step-indexed model addresses both circularities. In Noel we separate the two arguments, working throughout with discrete resource algebras and ordinary predicates.

For higher-order state we build on Nola's use of formulas as parameters to ghost state @nola. Libraries contribute operations to a common language of well-founded formulas. We can thus build resources that store formulas before giving the formulas a meaning. An invariant handle connects the two levels through a reusable conversion between the assertion the client sees and the denotation of the stored formula.

Consider a lock protecting a cell together with a reusable callback contract. If the thread creating the lock already holds the contract, it can use that evidence to justify the conversion and store a formula for the cell alone. We prove that a conversion requiring no such support is possible exactly when some formula denotes the assertion.

For programs we take the greatest and least fixed points of one operational transformer, following Matsushita @matsushita[ch. 1]. These give partial and total correctness, respectively. Our recursive proof rule for partial correctness builds on coinduction up to closure @byco. The programmer specifies procedures at their entry points. Closing those specifications under ordinary proof rules accounts for intermediate expressions.

We show that each of these rules preserves the ability to meet the next operational obligation, even when a continuation owns resources of its own. This lets us use the proposed contracts while checking the procedure bodies and discharge the assumptions together once every entry has passed the check. A library whose theorem holds under arbitrary pending specifications can thus accept a callback whose proof is still in progress.

In the Lean development @noel, we use both constructions to verify the reentrant job slot. The worker takes a resource from the slot along with a receipt naming the assertion it satisfies. It obtains the callback contract separately and can invoke the job while that contract is still a hypothesis. A second example, a compare-and-swap loop with a logically atomic specification, shows why permission to retry and justification for a recursive call require separate arguments. Whether Noel and Iris have the same expressive power remains open.

We assume familiarity with separating conjunction, the magic wand, and small-step semantics, and introduce other operations as they arise. @notation collects the notation, @declarations locates the proofs in Lean, and @supporting gives the supporting arguments.
