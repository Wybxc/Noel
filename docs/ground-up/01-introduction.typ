#import "layout.typ": *
#import "symbols.typ": *

= Introduction <intro>

In separation logic @sl, assertions describe resources. A Hoare triple @hoare can specify a program in terms of just the resources it uses. The frame rule then lets us apply the triple in a larger state, leaving the rest of that state untouched. Concurrent separation logic @csl extends this principle of local reasoning to programs in which ownership can pass from one thread to another. Shared invariants govern these transfers, allowing each thread to reason about its own accesses to shared memory.

A proof may track additional resources, called *ghost state*, that occupy no space in the running program. A ghost variable might simply record an integer. In higher-order concurrent separation logic, a library may need to record an assertion chosen by its client. For instance, the creator of an invariant can give several threads a *handle*, a shareable right to use it. To ensure that the threads agree on the assertion they must preserve, we might record the assertion itself under a common name.

In the usual model, assertions are all upward-closed predicates on valid resources. Suppose each assertion had a valid record that could occur on its own at a fixed name. For any set $S$ of assertions, “the resource contains a record of a member of $S$” would be such a predicate. A record in isolation passes this test exactly when its assertion belongs to $S$. This gives a distinct assertion for every subset of the assertion space, contradicting Cantor's theorem.

A different difficulty arises when procedure specifications depend on one another. A recursive procedure may pass itself as a callback to a library. The library has already been verified, yet its theorem asks us for a proof of the very contract we are trying to establish.

Iris @iris gives a unified treatment of higher-order state and recursive reasoning through step-indexing @stepindex. A step-indexed assertion has a meaning at each finite level of approximation. The assertion $later P$, read “later $P$”, holds unconditionally at index zero and requires $P$ at index $n$ when interpreted at index $n+1$. To interpret a resource that refers to a delayed assertion, it suffices to know what the assertion means at earlier levels @iris[§§4–7]. The same modality supports proofs about recursive programs through Löb induction. To establish $P$, we may assume $later P$. The weakest precondition for partial correctness places a later around the obligations following a physical step, allowing the proof to use the induction hypothesis after taking that step.

*The cost of later elimination in nested invariants.* Consider two Iris proofs that the same atomic $load(d)$ returns either $0$ or $1$. They differ in how the thread gains access to the cell. The invariant protecting it has body
$ I eqdef (d mapsto 0) or (d mapsto 1). $
Here $d mapsto v$ asserts ownership of the cell at $d$ with contents $v$. In the first proof we have a handle $H$ for this invariant. In the second we have only a handle $K$ for an outer invariant with body $H$. Assume we may open both together. Suppose an earlier program step has earned us a *later credit*, a resource we can spend to eliminate one later @credits[§1]. The arrows show what each proof step provides, leaving the closing obligations implicit.
#let action(label, width: 4.4em) = math.attach(math.stretch(sym.arrow.r, size: width), t: label)
#let trace(body) = text(size: 11.5pt, body)
#trace[$
  H & action("open inner") later I action("timeless") I, \
  K action("open outer")
  underbrace(later H action("spend one credit", width: #6.6em) H, "extra proof step")
  & action("open inner") later I action("timeless") I.
$]
In both proofs, opening the inner invariant yields $later I$. The points-to assertions are *timeless*, as is their disjunction, so we can recover $I$ within the opening update. Each branch gives us ownership of the cell and tells us which bit the load returns. We then return ownership and close the invariants in reverse order.

The extra work in the second proof concerns the later on the *handle*. Opening the outer invariant yields $later H$, while opening the inner one requires $H$. A handle is persistent, but it need not be timeless. Copying $later H$ only produces more copies of the delayed handle. The step of the load would remove the delay too late, since we need the inner invariant's contents to justify that very step.

The second proof saves the credit that the first can discard and spends it between the two openings to obtain $H$. A library can manage the credit internally, without changing the program or exposing the credit in its public contract. If the library can give the thread a copy of $H$ at initialization, the first proof applies directly.

For termination, a physical step alone cannot justify a recursive hypothesis. Otherwise Löb induction would let us prove termination for a procedure that simply calls itself. Iris accordingly omits this guard from its total weakest precondition @itwp. Nola @nola[§1.1] highlights the difficulty of combining ordinary well-founded induction with access to higher-order shared resources that are still delayed.

Simplifying the model addresses a different problem. _Iris on Indirection Theory_ @indirection[§§1 and 5.3] uses ordinary dependent types to avoid much of the work of mechanizing domain theory. Opening an invariant with body $P$ still yields $later P$, so the proof of our read faces the same delay.

In Rattle @rattle, a Rust-like language, opening an invariant immediately yields the assertion described by its stored formula. This use of formulas in invariants and borrows comes from Nola, a library within Iris @nola @rattle-origins. Rattle adapts the technique to its own program logic, formalized in AnTT without step indices. A formula can name a type or assert that a module declares a particular contract for a procedure. Callers can rely on that contract while the procedure's body is verified separately.

We began work on Noel @noel with the aim of reimplementing Rattle's program logic in Lean. We wanted a language-independent logic with the higher-order specifications familiar from Iris. In Rattle, a Hoare triple is a derivation about a computation tree and cannot itself occur inside an assertion. In Iris, weakest preconditions and Hoare triples are themselves assertions. A client can include a contract in a lock invariant or supply it to a library while verifying a recursive callback. By separating assertion storage from recursive reasoning, Noel supports both uses without step indices or a later modality.

== Representations of assertions

Immediate access to invariant bodies would be unsound with unrestricted allocation @iris[§8.2]. In Noel we first fix a language of well-founded formulas, construct a resource algebra capable of storing them, and then interpret the formulas as assertions over the resulting resources.

Even if no formula describes the desired assertion exactly, the client may have resources that supply what the formula leaves out. To establish an invariant, the client gives a formula and persistent evidence for converting in both directions between its meaning and the assertion. We call this a *supported representation*.

Return to our nested invariants. To install each one, we also need the resources to establish its initial body. The inner body $I$ has an exact formula. For the outer invariant we can store the formula for truth and retain the persistent handle $H$ in the conversion. One direction discards $H$, while the other recovers it from this evidence. The two openings now compose directly.
#trace[$ K action("open outer") H action("open inner") I. $]
The load requires the same ownership and returns a bit as before. We obtain that ownership without spending a credit, using the representations established at installation. After the read we close both invariants in reverse order.

The same idea lets a lock protect a private cell together with a reusable procedure contract. The formula need only describe the cell if the handle supplies the contract. The gain in expressive power is strict. In our model, starting from the empty resource, we can allocate an invariant whose body has no exact formula.

Other interfaces require more of the formula. Suppose one module hides the assertion describing a resource and another hides the precondition of a procedure that consumes it. To pass the resource to the procedure, a client may need to identify the two assertions before taking any program step. We show that an assertion has an *exact representation* if and only if the conversion can be established without supporting resources. For this class we construct saved propositions with immediate agreement. Two claims about the proposition saved under one name imply equality of the assertions.

== Modular reasoning about recursion

Following Matsushita @matsushita[ch. 1], we use a common monotone transformer expressing the obligations associated with one step of execution. Its greatest fixed point gives a weakest precondition for partial correctness, and its least fixed point gives one for total correctness. Both account for interference between threads and the creation of new threads. We prove safety for both judgments and termination of the entire thread pool under arbitrary scheduling for the total judgment.

Recall the recursive procedure that passes itself as a callback to a library. While verifying its body, we may assume its proposed contract. If the library theorem requires a fully verified callback, this assumption alone cannot establish its premise. An *open weakest precondition* records which procedure specifications a proof may assume. We state the library theorem for an arbitrary set of hypotheses shared by the callback contract and the conclusion. The same theorem then applies both during a recursive proof and to a fully verified callback.

For partial correctness we can discharge the hypotheses together once each contract meets its one-step obligation. A step into a procedure, for example, leaves us to verify its body under the proposed contracts. The body may make a recursive call and then continue with code for which we proposed no contract. Coinduction up to proof closure @byco admits intermediate judgments derived from the hypotheses. We justify the proof rules by relating them to the one-step transformer. Even an infinite chain of calls can meet the one-step obligations. Termination requires an additional argument.

== Contributions

We formalize these constructions and their soundness proofs in Lean. Starting with the shared bit (@resources), we distinguish formulas from assertions (@base) and develop the theory of representation (@storage) underlying invariants (@invariants) and saved propositions (@signatures). We derive common rules for partial and total correctness (@program) and show how a library can accept a recursive callback under assumptions (@recursion). In @soundness we justify the proof rules used to discharge those assumptions, including sequencing with a continuation that owns resources.

The two constructions meet in @linking, where a worker claims a job whose callback may itself invoke the worker. In @atomicity a failed compare-and-swap illustrates a further distinction. Recovering the client's logical update for another attempt and proving that the program can safely retry are separate uses of coinduction. In @discussion we examine the obstacles to combining these results in a logically atomic operation that accepts a recursive callback.

We assume familiarity with the basic connectives of separation logic and small-step operational semantics. @notation collects the notation, @declarations locates the Lean proofs, and @supporting provides further derivations.
