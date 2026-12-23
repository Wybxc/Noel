#import "layout.typ": *
#import "symbols.typ": *

= Introduction <intro>

A worker claims a closure by winning a compare-and-swap. What did it acquire? The machine gives it the old contents of a cell. The proof must give it permission to invoke the closure. Having a copy of the closure value alone gives no such permission.

Suppose the job reads a private cell. A concurrent separation logic can put ownership of that cell behind a shared invariant. The worker changes the slot to empty, takes the permission and closes the invariant in its empty state. The provider can now hide which cell the job reads. We would like to hide more. Let the provider choose an assertion $P$ describing everything a call requires. Let the slot implementation know only that it must hand over one instance of the right $P$. Let the job itself call back into the slot. What has to be true of the logic for this argument to keep working?

There are two distinct circularities here. A *resource* that remembers an assertion would seem to contain a predicate on the very space of resources we are trying to define. A *proof* that the worker can invoke its job may require the job's contract, while the proof of that contract uses the worker's. One circle concerns the existence of a type. The other concerns the justification of an inference.

The construction in _Iris from the Ground Up_ @iris treats both circularities together. A semantic observation has a natural-number index. A proposition guarded by the later modality $later P$ asks for $P$ at a smaller observation depth. At depth zero it places no demand. This shift supports a guarded construction of the assertion space and a form of induction in which $later P$ may be assumed while proving $P$. Using this induction for programs requires rules that account for when the delay can be discharged. An index here belongs to the model. The source machine has no instruction that decrements it.

We ask how much of the same modular reasoning survives when assertions are ordinary predicates on discrete resources. Noel takes its cue from Nola's parameterization of higher-order state @nola. A resource contains a *description*. On opening a shared object, clients use an ordinary semantic assertion, justified by a conversion established when the object was built. This requires evidence at some interfaces. An arbitrary program specification can occur inside an assertion without thereby acquiring a storable description.

For recursion the setting is different. There is already a complete order of assertions. One physical observation defines a monotone operation on families in this order. We show why its greatest fixed point permits divergence, how its least fixed point controls every thread, and how a separate closure lets a library reason with a pending contract. The decisive proof step is to turn a derivation under assumptions into a derivation that can answer the next physical observation.

The results concern the rules and programs stated here. They do not establish an expressive equivalence with Iris. We assume familiarity with separating conjunction, the magic wand and small-step semantics. The running example introduces the other devices at their point of use. Appendix A collects the notation. The accompanying Lean development @noel supplies the precise theorem statements.
