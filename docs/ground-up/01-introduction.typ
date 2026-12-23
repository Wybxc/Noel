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

Noel @noel addresses higher-order storage and recursive reasoning independently, without step indices or a later modality. Immediate access to invariant bodies would be unsound with unrestricted allocation @iris[§8.2], so we change what clients must establish at allocation time. To justify recursive proofs, we relate the rules of the logic to the steps of the program.

== Representations of assertions

Nola @nola is a library within Iris that lets users choose a language of formulas and an interpretation for them. Rattle @rattle, a Rust-like language, illustrates why this distinction matters in practice. Its program logic, formalized in AnTT, stores formulas in borrows and invariants. A formula can refer to a type or a specification by name, so a type can refer to itself through a lock or a dynamic trait object without step indices.

Following Nola, we first fix a language of well-founded formulas, construct a resource algebra capable of storing them, and then interpret the formulas as assertions over the resulting resources. When we establish an invariant in Noel, we supply a formula and persistent evidence that lets us convert in both directions between its meaning and the desired assertion. We call this a *supported representation*.

In Noel, installing each invariant requires a supported representation and the resources to establish its initial body. Here $I$ has an exact formula. For the outer invariant we can store the formula for truth and retain the persistent handle $H$ in the conversion. One direction discards $H$, while the other recovers it from this evidence. The two openings now compose directly.
#trace[$ K action("open outer") H action("open inner") I. $]
The load requires the same ownership and returns a bit as before. We obtain that ownership without spending a credit, using the representations established at installation. After the read we close both invariants in reverse order.

The same idea lets a lock protect a private cell together with a reusable procedure contract. The formula need only describe the cell if the handle supplies the contract. The gain in expressive power is strict. In our model, starting from the empty resource, we can allocate an invariant whose body has no exact formula.

Other interfaces require more of the formula. Suppose one module hides the assertion describing a resource and another hides the precondition of a procedure that consumes it. To pass the resource to the procedure, a client may need to identify the two assertions before taking any program step. We show that an assertion has an *exact representation* if and only if the conversion can be established without supporting resources. For this class we construct saved propositions with immediate agreement. Two claims about the proposition saved under one name imply equality of the assertions.

== Modular reasoning about recursion

Following Matsushita @matsushita[ch. 1], we use a common monotone transformer expressing the obligations associated with one step of execution. Its greatest fixed point gives a weakest precondition for partial correctness, and its least fixed point gives one for total correctness. Both account for interference between threads and the creation of new threads. We prove safety for both judgments and termination of the entire thread pool under arbitrary scheduling for the total judgment.

As in Rattle @rattle, we use a procedure's contract at call sites and verify its body separately. We propose specifications for a group of procedures and check their bodies under those assumptions. A recursive call may be followed by further computation for which we have proposed no specification. Coinduction up to proof closure @byco lets us derive these intermediate judgments as needed, provided we can justify the proof rules we use.

An *open weakest precondition* records which procedure specifications a proof may use as hypotheses. Recall the library that expects a proof of its callback's contract. An established contract remains available under additional hypotheses, but our proof of the callback still depends on the hypotheses we hope to discharge. We therefore quantify the library theorem over a common hypothesis environment for both the callback contract and the conclusion. A single proof then serves clients with verified callbacks and those in the middle of a recursive proof. For partial correctness we can discharge the assumptions together once each proposed specification meets its one-step obligation. Termination requires an additional argument.

== Contributions

We formalize these constructions and their soundness proofs in Lean. Starting with the shared bit (@resources), we distinguish formulas from assertions (@base) and develop the theory of representation (@storage) underlying invariants (@invariants) and saved propositions (@signatures). We derive common rules for partial and total correctness (@program) and show how a library can accept a recursive callback under assumptions (@recursion). In @soundness we justify the proof rules used to discharge those assumptions, including sequencing with a continuation that owns resources.

The two constructions meet in @linking, where a worker claims a job whose callback may itself invoke the worker. In @atomicity a failed compare-and-swap illustrates a further distinction. Recovering the client's logical update for another attempt and proving that the program can safely retry are separate uses of coinduction. In @discussion we examine the obstacles to combining these results in a logically atomic operation that accepts a recursive callback.

We assume familiarity with the basic connectives of separation logic and small-step operational semantics. @notation collects the notation, @declarations locates the Lean proofs, and @supporting provides further derivations.
