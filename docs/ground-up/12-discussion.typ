#import "layout.typ": *
#import "symbols.typ": *

= Discussion and related work <discussion>

In Iris a proof that compares two saved propositions and one that uses Löb induction to verify a procedure may both encounter a later. In Noel the first proof needs a representation precise enough to identify an assertion. The second needs a reason to rely on a specification whose proof is still in progress. The examples in @linking and @atomicity let us see what each solution demands of a library and its clients.

== Representability of assertions <limits-storage>

Iris developed from a logic of invariants and user-defined monoids @baseiris into the higher-order logic presented in _Iris from the Ground Up_ @iris. Its solution to the recursive dependence between resources and assertions draws on step-indexing, modal recursion @modal and guarded models @guarded. Changing the construction of the model need not remove the delay from proofs. Drawing on indirection via approximation @ind, _Iris on Indirection Theory_ constructs a logic using hereditary predicates while retaining Löb induction and guarded weakest preconditions @indirection[§3.5].

Like Nola @nola[§§2–4], we fix a language of formulas before constructing the resource algebra. Nola also introduces a derivability judgment for reasoning about changes in interpretation @nola[§6], applying its logic to proofs of total correctness in RustHalt @nola[§7]. In Noel, we hold the interpretation fixed and investigate what evidence suffices to relate a formula to the semantic assertion that a client wishes to store.

Rattle's invariant rules @rattle take a formula as an argument. A formula can name a type, allowing the type to refer to itself through a lock or a dynamic trait object. In Noel, clients state invariants in terms of assertions and supply representations at allocation.

In the lock of @storage the formula describes the cell, while the handle supplies the contract. In the slot of @naming two parties hide their assertions independently. Comparing formulas alone must settle whether those assertions agree. This requires exact representations. The empty-support theorem in @storage relates the two interfaces. An assertion has an exact representation precisely when it is representable without supporting resources (@fig-storage).

The difference is strict. In @separation we allocate an invariant from $emp$ whose body has no exact formula. The result is independent of whether a particular callback contract happens to have a representation. Immediate access to the invariant requires a persistent conversion at installation. Immediate agreement on named assertions requires both an exact formula and the restricted allocation rule of @receipts.

Noel allows independently written libraries to contribute algebra components and formula constructors to a common signature. The resource embeddings of @transport justify transporting their local resource laws into the larger algebra at a fixed code type. Extending the signature after an invariant has been allocated is a different problem, since both the type of formulas and the interpretation of those formulas may then change. The obstructions in @paradox and @diagonal rule out unrestricted naming in our model. They leave open how large an exact fragment we can preserve across such extensions.

*Existential witnesses.* Finding a witness and representing it are separate tasks. Transfinite Iris investigates the existential property of step-indexed logics and its role in proofs of liveness @tfi. In the model of @assertions, evaluating $tack.r exists x. med P(x)$ at the valid unit gives a witness that works at every valid resource by upward closure. When the entailment instead has a premise $H$, different resources satisfying $H$ may justify different witnesses. Even when a semantic assertion can be chosen uniformly, there is no guarantee that the assertion has an exact formula. In @hidden a saved proposition does both jobs for a particular existential over assertions. Agreement fixes its witness, and the pure check in the saved proposition certifies its exact representation.

== Recursive specifications and fixed-point reasoning <limits-recursion>

In Rattle @rattle, each module proves that its procedures meet their exported contracts. A linking theorem combines the proofs. In Noel we also want to pass a contract across a library boundary while its proof is still open. The theorem in @traversal makes this possible by quantifying over the hypotheses shared by the callback contract and the conclusion. A library theorem proved only for closed callbacks cannot in general acquire this capability by weakening.

The coinduction principle here is a form of weak respectfulness (@respectfulness). Our application requires checking that the program proof rules preserve the connection between open judgments and the operational transformer. In particular, sequencing must allow a resource-sensitive continuation to remain available after a step of the computation in its hole, while requiring that continuation to make immediate progress if the hole is already a value. The meet in @fig-closure lets us handle both cases with the same resources.

The operational semantics determines which steps can justify a recursive specification. _Program Logics à la Carte_ builds program logics from operations and handlers, interpreting a step event through the later modality in its partial correctness construction @plc[§6.1]. In Noel the transition relation gives the steps directly. A primitive rule must account for every transition covered by @fig-step. Adapting the construction to an effect language would require establishing which events correspond to the relevant operational transitions. In particular, a logical update that changes the mask does not by itself justify a recursive call.

Iris defines a total weakest precondition as a least fixed point without the guard used for partial correctness @itwp. Following Matsushita @matsushita[ch. 1, Eq. (1.10)], we take the least and greatest fixed points of a common transformer and obtain rules for both from the same one-step reasoning. A single argument establishing preservation of a frame, for example, suffices for both judgments.

Checking the proposed contracts makes the closure in @fig-closure equal to the greatest fixed point. Landin's knot in @linked illustrates why the same check cannot place it below the least fixed point. A rule for total recursive contracts would need evidence of well-founded descent, such as the decreasing measures used for calls in Rattle @rattle.

== Scope and open problems <questions-open>

*Recursive callbacks in atomic operations.* The loop in @cas-loop uses a recursive specification internally and exports a logically atomic triple about closed $wp$. We can pass this triple as an assertion, but its definition still fixes the judgment used for the operation. A more demanding client would pass in a callback whose own contract is still awaiting discharge. As in @traversal, the contract occurs negatively. An extension should let the operation accept the callback and establish its atomic guarantee in one hypothesis environment. We would then have to show how an open atomic specification participates in discharge.

*Observable behavior.* Our logically atomic examples identify the abstract transition associated with a successful comparison. Obtaining a theorem about complete concurrent histories would require relating these transitions to invocations and responses, including calls that are still pending. For a pointer-based stack, such a theorem would also have to account for allocation, pointer reuse and safe reclamation. The HeapLang proofs in this paper assume sequentially consistent memory. In Rattle @rattle, assertions can depend on a thread's view of memory. Extending Noel to weak memory would require a choice of observable events and a state interpretation appropriate to the underlying memory semantics.

*Progress guarantees.* On an infinite weakly fair run, a thread that remains enabled from some point onward is scheduled infinitely often. A separate theorem in Noel @noel gives a conditional response guarantee for such runs. Suppose a worker remains enabled whenever its request is pending. Assume that a natural-valued rank never increases across steps that leave the request pending and strictly decreases whenever the worker itself takes such a step. If the request remained pending indefinitely, weak fairness would imply infinitely many strict decreases of the rank, which is impossible. Hence the request is eventually answered.

A thread spinning on a lock may, for example, be scheduled infinitely often while losing every comparison. Weak fairness alone provides no rank satisfying the required conditions, and stronger assumptions about the competing threads may be necessary. By comparison, adequacy for $twp$ guarantees termination of the entire pool under every schedule.

*Portability.* The Lean construction uses dependent types to package a signature and associate a choice of argument type with each operation. A small HOL4 experiment in @noel establishes transport along equality for a fixed formula. Reproducing the general model in simple type theory would also require a way to accommodate the varying argument types of operations in @fig-codes.

== Conclusion

A resource model must exist before we can ask which programs its assertions describe. Noel breaks the dependence of resources on assertions by storing formulas and interpreting them only once the resource algebra is in place. Within the resulting assertion space we can take fixed points, first to define what it means for a program to meet a specification and then to determine what follows from specifications taken as hypotheses.

The reentrant worker shows why it is useful to keep the two arguments separate. A producer can install the slot invariant before proving that the job meets its contract. A worker can use that contract while the proof is still in progress, without examining the invariant's representation. Agreement identifies the resources needed for the call. The proofs of the bodies and the physical steps into them justify the contract the worker uses.

The same distinction reappears in a retry loop. Recovering an atomic update on abort is a fact about a logical resource. Making the next call safely is a fact about execution. We can establish each by coinduction without introducing a common notion of delay.

Whether Noel and Iris have the same expressive power remains open. A concrete test is a logically atomic operation that accepts a recursive callback. Its specification must return the client's resources on an abort, admit the callback under assumptions, and still account for every step of the operation when those assumptions are discharged.
