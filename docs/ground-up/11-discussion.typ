#import "layout.typ": *
#import "symbols.typ": *

= Discussion and related work <discussion>

A proof that uses Löb induction to verify a procedure and a proof that compares two saved propositions may both encounter a later in Iris. In Noel the former needs a reason to rely on a pending contract. The latter needs a representation precise enough to identify an assertion. These requirements can be met independently, as the worker illustrates. Whether Noel and Iris have the same expressive power remains open.

== What must be representable <limits-storage>

Iris grew from a logic of invariants and user-defined monoids @baseiris into the higher-order logic of _Iris from the Ground Up_ @iris. The delay described in @intro is related to modal recursion @modal and guarded models @guarded. Changing how the model is built need not remove the delay from proofs. Drawing on indirection via approximation @ind, _Iris on Indirection Theory_ uses hereditary predicates while retaining Löb induction and guarded weakest preconditions @indirection[§3.5].

Noel follows Nola in fixing a type of formulas before constructing the resource algebra @nola[§§2–4]. Nola introduces a derivability judgment for reasoning about changes of interpretation @nola[§6] and applies the logic to total correctness in RustHalt @nola[§7]. We hold the interpretation fixed and study the evidence needed to store an assertion.

The choice depends on what clients will do with the assertion. In the lock, a client that obtains the protected cell can recover the accompanying contract from evidence kept in the handle. In the slot, the grant and the offer arrive independently. To identify the two assertions from code agreement alone, the receipts require exact denotations. As @fig-storage shows, exactness is also what remains of supported representation when the conversion must work without any supporting resources.

Choosing a larger signature at the start lets independently written libraries share one interpretation. Transporting an already allocated handle to a richer signature raises a different problem. The embedding in @transport moves resources at a fixed code type. A change of signature can change both the type of codes and their denotations. The arguments of @paradox rule out unrestricted naming in our model. They leave open how large an exact fragment can be maintained across extensions.

*Existential witnesses.* Finding a witness and representing it are separate tasks. Transfinite Iris studies the existential property of step-indexed logics and its role in liveness proofs @tfi. In @assertions, evaluating $tack.r exists x. med P(x)$ at the valid unit gives a witness that works everywhere by upward closure. Under a premise $H$, different resources satisfying $H$ may give different witnesses. Even a uniform choice of a semantic assertion as witness would supply no formula for it. The receipt in @receipts does both jobs, fixing the witness and certifying its representation.

== What justifies a recursive call <limits-recursion>

Rattle @rattle separates reasoning at a call site from linking contracts to procedure bodies. Its borrows and invariants can store formulas referring to types and specifications, and proofs of termination use a decreasing measure. In Noel this separation affects the statement of a higher-order library theorem. The traversal of @traversal works for a pending callback because its theorem quantifies over the hypothesis environment. A closed theorem with a callback premise cannot in general acquire this property by weakening.

The cost of relying on a pending contract depends on the presentation of the language. _Program Logics à la Carte_ builds logics from operations and handlers. Its partial correctness construction interprets a step event through the later modality @plc[§6.1]. In Noel the transition relation determines which steps count. A new primitive rule must account for every transition in @fig-step. For an effect language one would first have to justify which events correspond to such transitions. A mask change alone cannot justify a call.

Iris defines its total weakest precondition as a least fixed point without the guard used for partial correctness @itwp. Following Matsushita @matsushita[ch. 1, Eq. (1.10)], we use one operator for both judgments. A single proof that it preserves a frame covers both. The recursive proof rule depends on the choice of fixed point. Checking the entries makes the closure of @fig-closure equal to the greatest fixed point. Landin's knot shows why that check does not place the closure below the least fixed point. A general rule for total recursive contracts would need evidence of well-founded descent as well.

== Open problems <questions-open>

*Recursive callbacks in atomic operations.* The loop proof in @cas-loop uses a pending contract internally and exports a triple about closed $wp$. A more demanding client would pass in a callback whose contract is itself pending. The negative occurrence of the callback contract in @traversal suggests a precise test for an extension. The operation should accept the callback and prove its result in the same hypothesis environment, with a separate argument for discharge.

*Histories and progress.* For a pointer-based stack, a history theorem would have to relate commits to invocations and responses and account for allocation and reclamation. Moving to weak memory would also require a choice of observable events and a state interpretation that accounts for them.

A progress theorem needs different information. On an infinite weakly fair run, a thread that remains enabled from some point onward is scheduled infinitely often. Noel @noel proves a conditional response theorem for such runs. Let a worker stay enabled while a request is pending. On steps that leave the request pending, let a natural-valued rank never increase and decrease strictly whenever the worker itself steps. If the request remained pending forever, weak fairness would force infinitely many strict decreases. Hence the request is eventually answered.

A thread spinning on a lock can be scheduled infinitely often and lose every comparison. Applying the theorem to acquisition therefore still requires proving the rank conditions, perhaps under stronger assumptions on competing threads. Accessibility of the whole pool would demand termination under every schedule.

*Portability.* Lean uses dependent types to package a signature and choose an argument type for each operation. A small HOL4 experiment in @noel checks transport along equality with a fixed formula. Reproducing the model in simple type theory would also require an account of the varying argument types in @fig-codes.

When the worker wins the race, it closes the invariant around the empty slot and keeps the private cell. The producer can install that invariant without a proof of the callback contract. The worker can use the contract before we discharge the recursive group. Agreement on a stored formula tells us that the winner owns precisely what the job requires. The proofs of the two bodies, together with the physical steps into them, justify the contract the winner uses.
