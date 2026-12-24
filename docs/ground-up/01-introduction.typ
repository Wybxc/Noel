#import "layout.typ": *
#import "symbols.typ": *

= Introduction <intro>

In separation logic @sl, assertions describe the resources a program uses. In concurrent separation logic @csl, they also describe the resources that threads can transfer to one another. One of the distinctive features of Iris @iris is that its assertions can themselves refer to other assertions and to program specifications. A concurrent library can protect resources described by an assertion chosen by its client, associate a logical name with that assertion, or take the specification of a client procedure as part of its own precondition. These forms of higher-order reasoning allow us to verify the library without knowing how its clients will represent their resources or implement their procedures.

Much of this flexibility is made possible by step-indexing @stepindex. An assertion in Iris has a meaning at each finite level of approximation. The *later modality*, written $later P$, expresses a delay in this interpretation. It holds unconditionally at index zero, and at index $n+1$ it holds exactly when $P$ holds at index $n$. By referring to assertions at earlier levels, the resource model can accommodate resources that themselves describe assertions. The same modality supports the definition of recursive predicates and provides a principle for reasoning about recursive programs. Through Löb induction, we can establish a proposition $P$ by proving it under the assumption $later P$. In a proof of partial correctness, we can use this hypothesis to reason about the computation remaining after a physical step.

The later modality thus gives a uniform account of several forms of higher-order and recursive reasoning. It also affects both how specifications are proved and how they are formulated.

*Later in proofs.* Consider a shared cell at address $d$ whose contents are always either $0$ or $1$. We protect it with an invariant whose body is

$ I eqdef (d mapsto 0) or (d mapsto 1). $

Here $d mapsto v$ asserts ownership of the cell at $d$ with contents $v$. Suppose we wish to prove that an atomic $load(d)$ returns a bit. In one proof we have a handle $H$ for this invariant. In another we have only a handle $K$ for an outer invariant whose body is $H$. Assume the two invariants may be open at the same time. We are verifying the same read with the same desired result. What differs is how we obtain access to the cell.

Opening an invariant in Iris makes its body available under a later. In the first proof, opening $H$ gives us $later I$. Since the points-to assertions are *timeless*, so is their disjunction, and we can recover $I$ within the opening update. In the second proof, opening the outer invariant gives us $later H$, but opening the inner invariant requires $H$ itself. Although the handle is persistent and can therefore be shared, it need not be timeless.

The step of the load would allow us to eliminate a later, but we need access to the cell to justify that very step. One solution is to retain a *later credit* earned by an earlier program step and spend it between the two openings @credits[§1]. The arrows below show what each proof step provides, leaving the closing obligations implicit.

#let action(label, width: 4.4em) = math.attach(
  math.stretch(sym.arrow.r, size: width),
  t: label,
)
#let trace(body) = text(size: 11.5pt, body)

#trace[$
  H & action("open inner") later I action("timeless") I, \
  K action("open outer")
  underbrace(
    later H action("spend one credit", width: #6.6em) H,
    "extra proof step",
  )
  & action("open inner") later I action("timeless") I.
$]

Once we obtain $I$, each disjunct tells us which bit the load returns. We read the cell, return its ownership, and close the invariants in reverse order. Both proofs succeed. In the second, we have had to carry a credit from an earlier step to the point where we need $H$. A library that earns the credit itself can keep this bookkeeping out of its public contract.

*Later in specifications.* A delay can also affect what a library promises its clients. Consider two independently verified libraries that exchange a resource. The first supplies a resource described by $P$, while the second requires one described by $Q$. Each library hides its assertion independently. To retain the connection between the two, they can share a ghost name $gamma$ that identifies the assertion describing the resource.

Iris provides this abstraction in the form of *saved propositions* @iris2[§4.3]. Write $gamma saved P$ for a persistent claim that the proposition saved under $gamma$ is $P$. The Iris library @iris-saved provides the agreement rule

$ (gamma saved P) sep (gamma saved Q)
  tack.r later (P equiv Q). $

Here $P equiv Q$ is equality internal to Iris. Suppose the second library supplies $Q wand R$, a *magic wand* that lets the client exchange a resource satisfying $Q$ for one satisfying $R$. With $P$ and $P equiv Q$ the client could rewrite $P$ to $Q$ and apply the wand. With $P$ and $later (P equiv Q)$ the same reasoning under the later yields $later R$.

If the client needs $R$ to justify its very next step, $later R$ alone need not suffice. The client could spend a later credit in a logical update. Alternatively, the libraries could package the resource and the wand together under a single existential quantifier, giving them the same hidden assertion by construction.

The distinction between immediate and delayed agreement thus affects how independently specified libraries can be composed.

Termination brings a further difficulty. A physical step can justify the use of a guarded hypothesis in a partial-correctness proof. By itself it cannot justify a claim of termination, since a procedure that calls itself indefinitely also takes steps. Iris accordingly omits the later guard used for partial correctness from its total weakest precondition @itwp. A well-founded argument must still account for any delays encountered when accessing higher-order resources @nola[§1.1].

Several developments of Iris address these difficulties. Later credits @credits let a proof retain and transfer the ability to eliminate a later. _Iris on Indirection Theory_ @indirection[§§1 and 5.3] simplifies the construction of higher-order ghost state while retaining the later on invariant access. Nola @nola constructs forms of higher-order ghost state that provide immediate access to assertions and uses them to reason about termination within Iris.

The program logic of Rattle @rattle, a Rust-like language, takes up Nola's idea of storing formulas in invariants and borrows @rattle-origins. Formalized directly in AnTT, this logic dispenses with step-indexing. Opening an invariant gives immediate access to the assertion its formula describes. Rattle combines this approach with modular procedure contracts. A formula can express, for instance, that a module declares a particular contract for a procedure. Callers may rely on such contracts while the procedure bodies are verified separately.

We began work on Noel @noel with the aim of reimplementing Rattle's program logic in Lean. We wanted to retain its later-free design while developing a language-independent logic with the higher-order specifications familiar from Iris. One important difference concerns Hoare triples @hoare. In Rattle, a triple is a derivation about a computation tree and cannot itself occur inside an assertion. In Iris, a triple is itself an assertion. A client can include it in the body of an invariant, combine it with other assertions, or pass it to a higher-order library as a callback specification.

To accommodate these uses, Noel separates two roles played by the later modality in Iris. The first concerns the construction of resources that describe assertions. The second concerns reasoning about programs whose specifications depend on one another. We develop a separate construction for each, without introducing a logical notion of delay.

== Representations of assertions

Allowing resources to contain arbitrary assertions would make the definition of resources depend on the very predicates we define over them. In the model we study, assertions are all upward-closed predicates on valid resources. Suppose every assertion had its own distinguishable record that could occur in isolation at a fixed name. For any set $S$ of assertions, “the resource contains a record of a member of $S$” would be such a predicate. An isolated record of $P$ passes this test exactly when $P in S$. This gives a distinct assertion for every subset of the assertion space, contradicting Cantor's theorem.

Following Nola and Rattle, we avoid this difficulty by distinguishing formulas from assertions. We first fix a language of well-founded formulas and construct a resource algebra that can store them. Only then do we interpret the formulas as assertions over the resulting resources.

The distinction matters at the interface of an invariant. Immediate access to the body would be unsound with unrestricted allocation @iris[§8.2]. Yet a client may wish to protect an assertion for which the formula language has no exact description. A formula can still be useful if the client has additional resources that supply the information it leaves out.

Consider again the nested invariants. The inner body $I$ describes the cell and has an exact formula. The outer invariant protects the persistent handle $H$. We need not find a formula that describes $H$ exactly. We can store the formula for truth and retain a copy of $H$ in the outer handle $K$. When we open the outer invariant, that copy supplies $H$. When we return $H$ to close it, the proof can discard the returned copy and reestablish truth.

The two openings now compose directly, without spending a credit.

#trace[$ K action("open outer") H action("open inner") I. $]

We call this way of relating a formula to an assertion a *supported representation*. The support describes the resources available to choose a formula and establish a persistent conversion between its denotation and the assertion. The handle retains the conversion for use in both directions, on every opening and closing. At allocation we must also supply the resources that establish the initial body.

The same idea applies to a lock protecting a private memory cell together with a reusable procedure contract. If the handle supplies the contract, the formula stored in the invariant need only describe the cell. The gain in expressive power is strict. In our model we can allocate an invariant from the empty resource even though no formula denotes its body exactly.

Not every use of higher-order ghost state admits such a division of information. Recall the two libraries that wish to identify the assertion describing their exchanged resource. A single formula might represent different assertions under different supporting resources. Agreement on the formula would then be insufficient to establish agreement on the assertions.

For this purpose we use an *exact representation*, a formula whose denotation equals the assertion. We show that an assertion has an exact representation if and only if it has a supported representation with empty support. In Noel we can save any such assertion under a fresh name. The agreement rule now gives
$ (gamma saved P) sep (gamma saved Q) tack.r pure(P=Q). $
The conclusion is a pure equality of semantic assertions. The client can use it to rewrite $P$ to $Q$ and apply the wand to obtain $R$ immediately. The cost of this stronger guarantee falls on the party that allocates the name, who must supply an exact representation.

== Modular reasoning about recursion

When program specifications are themselves assertions, they can be used as parameters to other specifications. In particular, a library can describe the behavior of a higher-order operation in terms of the contract of its callback.

Suppose a library traverses a list of trees, applying a client procedure to each tree. We can implement a recursive tree copier by passing the copy procedure itself to this traversal. The library has already been verified, and its specification tells us how to establish the result of the traversal from a contract for the callback.

To use the library theorem in the proof of the copier, we need the contract of the very procedure we are trying to verify. Structural induction on the input tree gives us the contract for its children. The library theorem asks for a callback that works on *every* tree. Inspecting the traversal's implementation would tell us which trees it visits, but doing so would defeat the purpose of verifying the library independently.

We would like to use the proposed contract provisionally, including when we pass it to another library. To express this, Noel introduces an *open weakest precondition*. It records the procedure specifications a proof may use as hypotheses. We state the library theorem for an arbitrary set of hypotheses shared by the callback contract and the conclusion. The same theorem thus applies both to ordinary clients and to clients in the course of a recursive proof.

The remaining task is to justify the assumptions. Following Matsushita @matsushita[ch. 1], we formulate the operational obligations of program specifications using a common monotone transformer. Its greatest fixed point describes partial correctness, while its least fixed point describes total correctness.

For partial correctness, we adapt the principle of coinduction up to proof closure @byco. We can discharge a collection of proposed specifications together once each meets its one-step obligation. In justifying the residual computation, we may use any judgment derived from the proposals by proof rules that satisfy a compatibility condition. In the tree copier, a step into the body leaves a traversal whose specification follows from the proposed contract of the copier.

The step into the body justifies the coinductive argument. The proof that follows can use the traversal theorem without examining the library's implementation or its proof.

In Löb induction the later modality marks a hypothesis as provisional. Here we record the hypotheses under which a judgment holds and justify them separately. This argument establishes partial correctness. Termination requires an additional argument for well-founded progress.

== Contributions

Noel is a language-independent concurrent separation logic formalized in Lean. Its construction separates the representation of higher-order state from the treatment of recursive program specifications.

- We develop a theory of supported and exact representations of assertions. Supported representations let invariants protect assertions that no formula denotes exactly. Exact representations support saved propositions with immediate agreement. We establish a strict separation between these two notions of representability.

- We construct partial and total weakest preconditions from a common operational transformer. Both guarantee safety for all threads. The total judgment also guarantees termination of the entire thread pool under arbitrary scheduling. For modular reasoning about recursive specifications, we develop open weakest preconditions and prove the soundness of discharging assumptions by coinduction up to proof closure.

- We formalize these constructions in Lean and illustrate their interaction through a reentrant job slot, whose worker may execute a callback that invokes the worker itself. We also develop a logically atomic specification for a compare-and-swap loop, distinguishing the recovery of logical resources from the operational reasoning that justifies another attempt.

We begin with the resource model (@resources) and the interpretation of formulas (@base). We then develop the theory of representation (@storage) and apply it to invariants (@invariants) and saved propositions (@signatures). We turn next to program verification (@program), higher-order library specifications (@recursion), and the justification of recursive assumptions (@soundness). The reentrant worker (@linking) brings the two constructions together. The compare-and-swap loop (@atomicity) illustrates the two uses of coinduction. We conclude with a discussion of the scope of the logic and the questions that remain open (@discussion).

We assume familiarity with the basic connectives of separation logic and small-step operational semantics. @notation collects the notation, @declarations locates the Lean proofs, and @supporting provides further derivations.
