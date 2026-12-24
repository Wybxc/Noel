#import "layout.typ": *
#import "symbols.typ": *

= Weakest preconditions for concurrent programs <program>

#let forkpost = $Phi_"f"$
#let fs = $arrow(e)_"f"$
#let cat = math.class("binary", $plus.double$)
#let termpool = $cal(T)$

A loop $ell$ steps back to itself. A load from an unallocated cell gets stuck. Neither returns a value, yet only the first is safe. Total correctness must rule out both.

== Two fixed points for a deterministic single-state machine <pure-programs>

Consider a deterministic machine with one state, no forks and no ghost updates. Every expression is a value, has a unique successor, or is stuck. Given a postcondition $Phi$, we would like the precondition $X(e,Phi)$ to satisfy the corresponding equation, writing $e'$ for the successor when it exists.
$ X(v,Phi)=Phi(v), quad X(e,Phi)=X(e',Phi), quad X(e_"stuck",Phi)=fls. $
These equations determine $X$ uniquely for every expression whose execution reaches a value or gets stuck after finitely many steps.

At the loop the equation reduces to $X(ell,Phi)=X(ell,Phi)$. Any assertion satisfies it. The greatest fixed point chooses $tru$, allowing safe divergence, while the least chooses $fls$, as in Dijkstra's terminating weakest precondition @fixed.

The choice depends on what the client of a specification needs to establish. A proof of *partial correctness* must guarantee that execution remains safe and that any returned value satisfies $Phi$. A proof of *total correctness* must additionally guarantee that execution terminates. With nondeterminism, both judgments must account for every possible successor. Merely imposing a condition on all successors would accept a stuck expression vacuously. For a non-value, we must therefore require both the existence of a step and a proof covering every possible transition.

Write $F$ for the operation that examines the current expression and uses a candidate precondition $X$ for its successors. The operation is monotone if weakening the preconditions of the successors can only weaken the resulting precondition. On a complete lattice, with $<=$ denoting entailment or its pointwise extension, the Knaster–Tarski theorem @tarski gives the least and greatest fixed points
$ mu F = ⋀ \{X med bar.v med F(X) <= X\}, quad
  nu F = ⋁ \{X med bar.v med X <= F(X)\}, $
together with their respective principles of induction and coinduction.
$ F(X) <= X ==> mu F <= X, quad X <= F(X) ==> X <= nu F. $
Neither principle requires continuity or a bound on the number of iterations.

Following Matsushita @matsushita[ch. 1, Eq. (1.10)], we obtain partial and total correctness by taking both fixed points of the same transformer $F$. To extend the preceding equations to a concurrent machine, we must account for changes to the shared state between steps, access to invariants, and the creation of new threads.

== Operational semantics and state interpretation <state>

Fix types $Expr$, $Val$, and $State$. Values embed into expressions, admit a partial inverse defined exactly on the image, and take no steps. Write $red(e,sigma)$ when $e$ can step in state $sigma$. A thread about to load from a cell may own just that cell, whereas the transition relation takes the entire physical state $sigma$ as input. We connect the resources used in a proof to the physical state through a *state interpretation* $S(sigma)$, maintained jointly across the execution of all threads. In the heap model of @heap, for example, the state interpretation owns the authoritative heap. Together with a fragment for a cell, it determines the value that a load from that cell will return.

The physical state may change between two successive steps of the same thread. A precondition that committed to a particular shared state could therefore cease to be useful while the thread waited to run. For each step we ask the proof to accept $S(sigma)$ under a wand for an arbitrary $sigma$ and return $S(sigma')$ for the state reached after the step. When other threads execute, our thread's private resources remain in the frame. The next time it runs, it combines these resources with the state interpretation of the machine's current state.

== Obligations for forked threads <fork>

A thread step $(e,sigma) step (e',sigma',fs)$ yields the residual expression $e'$, the new state $sigma'$, and a finite list $fs$ of newly created threads, empty for ordinary steps. We lift it to a step of the thread pool as follows.

#align(center, infer(
  $(e,sigma) step (e',sigma',fs)$,
  $(T_1 cat [e] cat T_2,sigma) poolstep (T_1 cat [e'] cat T_2 cat fs,sigma').$,
))

The active thread keeps its position between $T_1$ and $T_2$. Its children join the end of the pool. The head of the pool remains the main thread even after it returns. A parent may fork two children and finish before either child has taken a step. Although its own postcondition need not mention the results of its children, their behavior still matters to the correctness of the program as a whole. A stuck child violates safety, and a diverging child violates total correctness. We assign every newly created thread a common postcondition $forkpost$ and require a separate precondition for each child. For a candidate precondition $X(msk,e,Phi)$, the obligations for the children combine as
$ bigast_(a in fs) X(top,a,forkpost) = bigast_(i=1)^n X(top,e_i,forkpost)
  quad "for" quad fs=[e_1,dots,e_n]. $
Each child starts with the full mask, independently of the mask at which its parent performs the fork. The separating product counts occurrences in the list. Even if two children have identical expressions, each requires its own share of the resources needed for execution.

== A common transformer for partial and total correctness <transformer>

Fix $S$, $forkpost$ and a complete BI $A$ equipped with same-mask introduction and the update laws in @fig-masks. At each triple $q=(msk,e,Phi)$ of a mask, an expression and a postcondition, $F(X)(q)$ specifies what must be established about the present computation if its residuals and newly created threads may subsequently be justified by $X$. The state, mask and fork clauses follow Iris @iris[Fig. 14 and §7.3]. We fix the state interpretation $S$ throughout. The updates on either side of a step refer to the same world satisfaction assertion as in @fig-world. Neither the update nor the obligation for the successor introduces a later modality. We need only the laws of fancy updates here. Their concrete interpretation will matter for adequacy.

#formal(<fig-step>)[The one-step transformer $F$ with state interpretation $S$ and fork postcondition $forkpost$. Here $red(e,sigma)$ means that a step is possible. The separating product over $fs$ counts repeated occurrences.][
  $ X, F(X) : mask times Expr times (Val -> A) -> A $
  *Values* $(v in Val)$
  $ F(X)(msk,v,Phi) eqdef fupd(msk) Phi(v) $
  *Non-values* $(e in.not Val)$
  $ &F(X)(msk,e,Phi) eqdef forall sigma. med S(sigma) wand fupd(msk,emptyset) paren.l pure(red(e,sigma)) and \
    &quad forall e',sigma',fs. med pure((e,sigma) step (e',sigma',fs)) => \
    &quad fupd(emptyset,msk) paren.l S(sigma') sep X(msk,e',Phi) sep bigast_(a in fs) X(top,a,forkpost) paren.r paren.r $
  *Partial and total weakest preconditions*
  $ wp_msk e post(Phi) eqdef (nu F)(msk,e,Phi) quad quad twp_msk e post(Phi) eqdef (mu F)(msk,e,Phi) $
  *Hoare triple*
  $ triple(P,e,Phi,msk) eqdef always (P wand wp_msk e post(Phi)) $
]

For a value $v$, the remaining obligation is to establish $Phi(v)$, possibly using a logical update that leaves the mask unchanged. For a non-value, we accept the state interpretation and perform an update from $msk$ to $emptyset$. This gives the proof an opportunity to open invariants before the physical step, setting aside any unused permissions for subsequent restoration. We must then establish reducibility and account for every possible transition. After each transition, the return update restores the original mask and the state interpretation for the new physical state. The remaining resources establish $X$ for the residual expression and for every occurrence of a newly spawned child. We make no commitment to the state in which any of these threads will next run.

All occurrences of $X$ in @fig-step are positive, since neither the antecedent of the wand nor that of the implication depends on $X$. Consequently, $F$ is monotone, and its least fixed point lies below its greatest fixed point. The choice of fixed point applies to the children as well as the main residual. Under $twp$, a child must terminate even if its result will be ignored. A parent that returns after forking a safe but diverging child may therefore satisfy $wp$ without satisfying $twp$. On the machine of @pure-programs, taking $S=emp$ and updates to be the identity recovers our original equations.

== Hoare triples <callback>

A procedure library typically proves $P tack.r wp_msk e post(Phi)$ once, and its clients invoke the procedure many times. Following Iris @iris[Fig. 14], we internalize the specification as a boxed wand (@fig-step). The law connecting the two forms is
$ tack.r triple(P,e,Phi,msk) quad "iff" quad P tack.r wp_msk e post(Phi). $
From left to right, use #rule-name[box-elim] and #rule-name[wand-elim]. Conversely, #rule-name[wand-intro] gives the wand at $emp$, and $emp$ is persistent, so #rule-name[box-intro] supplies the box. For total correctness we use $always (P wand twp_msk e post(Phi))$, written with the prefix `TOTAL` in Lean. We omit the mask when it is $top$. In a postcondition $post(v. med Q(v))$ the variable $v$ denotes the return value.

The distinction between a triple and its unboxed wand matters when the specification is itself an input. Suppose a client owns $d mapsto v$. It can use that ownership to provide a single read with no further input,
$ d mapsto v tack.r emp wand wp load(d) post(r. med pure(r=v) sep d mapsto v). $
The wand captures the cell. If the client could duplicate this promise, two reads could each return full ownership. A reusable read instead takes $d mapsto v$ as its precondition. A second call can then use the ownership returned by the first. This separation between a reusable contract and a spatial input will matter for callbacks in @recursion.

== Common rules for partial and total weakest preconditions <rules>

The order of the fixed points gives #rule-name[twp-wp] in @fig-wp-rules. The other rules hold for both fixed points. In particular, #rule-name[wp-unfold] lets us move in both directions between a closed judgment and the one-step condition. We give the derivations in @ordinary. Framing illustrates how an argument about a single step can yield a rule for both judgments.

#formal(<fig-wp-rules>)[Closed weakest preconditions. Use either $wp$ or $twp$ for all occurrences of $bothwp$ in a rule. In #rule-name[wp-pure] and #rule-name[wp-fork], the non-value $e$ has exactly the indicated transition in each state. The context $K$ lifts and reflects steps. In #rule-name[wp-atomic], every step of the non-value $e$ returns a value in its own thread.][
  #named-rules(
    [*Closed judgments*],
    ("twp-wp", $twp_msk e post(Phi) tack.r wp_msk e post(Phi)$),
    ("wp-unfold", $bothwp_msk e post(Phi) both F(bothwp)(msk,e,Phi)$),
    [*Values and logical updates*],
    ("wp-val", $bothwp_msk v post(Phi) both fupd(msk) Phi(v)$),
    ("wp-update", $fupd(msk) (bothwp_msk e post(Phi)) tack.r bothwp_msk e post(Phi)$),
    [*State-preserving steps*],
    ("wp-pure", $forall sigma. med (e,sigma) step (e',sigma,[])$, $bothwp_msk e' post(Phi) tack.r bothwp_msk e post(Phi)$),
    ("wp-fork", $forall sigma. med (e,sigma) step (v,sigma,[a])$, $bothwp_top a post(forkpost) tack.r bothwp_msk e post(r. med pure(r=v))$),
    [*Postconditions and sequencing*],
    ("wp-post-frame", $forall v. med Phi(v) sep R tack.r Psi(v)$, $bothwp_msk e post(Phi) sep R tack.r bothwp_msk e post(Psi)$),
    ("wp-wand", $bothwp_msk e post(Phi) sep (forall v. med Phi(v) wand Psi(v)) tack.r bothwp_msk e post(Psi)$),
    ("wp-cut", $ &bothwp_msk e post(Psi) sep (forall v. med Psi(v) wand bothwp_msk K[v] post(Phi)) \
        &quad tack.r bothwp_msk K[e] post(Phi) $),
    ("wp-bind", $bothwp_msk e post(v. med bothwp_msk K[v] post(Phi)) tack.r bothwp_msk K[e] post(Phi)$),
    [*Atomic steps*],
    ("wp-atomic", $e med "is physically atomic"$, $fupd(msk,msf) (bothwp_msf e post(v. med fupd(msf,msk) Phi(v))) tack.r bothwp_msk e post(Phi)$),
  )
]

*Framing.* Take two families $X,Y$ satisfying the following relation for every $msk,e,Phi,Psi$ and frame $R$.
$ (forall v. med Phi(v) sep R tack.r Psi(v)) quad ==> quad X(msk,e,Phi) sep R tack.r Y(msk,e,Psi). $
We first show that the relation also holds between $F(X)$ and $F(Y)$. For a value, we frame $R$ through the update and apply the premise on postconditions. For a non-value, we carry $R$ through both updates and use the relation for the main residual with this frame. Each child retains its own postcondition, so the relation applies to its judgment with $emp$. No duplication of $R$ is necessary, even if the expression spawns an arbitrary number of threads.

The order-theoretic argument in @frames lifts this preservation property to both extremal fixed points and relates it to the frame-preserving core of a predicate transformer @fsl[§6.1]. The frame may depend on parameters fixed before the call. We thus obtain #rule-name[wp-post-frame] for both $wp$ and $twp$.

*Sequencing.* Let $K$ be an evaluation context that maps non-values to non-values. It lifts steps of the expression in its hole while preserving state changes and spawned children, and every step of $K[e]$ for a non-value $e$ reflects back to a step of $e$. To establish the closed rule #rule-name[wp-bind], we use coinduction for $wp$ on an enlarged family and induction for $twp$ on a strengthened family. If the hole contains a value, unfolding the premise gives a same-mask update that can be composed into the continuation. Otherwise, lifting gives reducibility of the whole expression, and reflection allows each of its transitions to be accounted for by the premise about the hole. The continuation is attached only to the main residual, leaving the child obligations unchanged.

A caller often holds a specification of $e$ with a postcondition $Psi$ chosen independently of $K$. The caller supplies a wand that takes each $Psi(v)$ to the judgment for $K[v]$. Applying #rule-name[wp-wand] with this continuation and then #rule-name[wp-bind] gives #rule-name[wp-cut]. The continuation may own resources throughout the execution of $e$.

In the derivation of the bind rule we could unfold the judgment for the expression in the hole. A recursive contract that we have merely assumed does not yet give us this right. We will return to this distinction in @recursion.

*Primitive operations.* The transformer also gives a direct way to establish rules for individual instructions. Let $e$ be a non-value and suppose $S(sigma) sep R$ entails a pure guard $G(sigma)$ guaranteeing reducibility. If every transition from such a state returns a value $v$, spawns no children and satisfies
$ S(sigma) sep R tack.r fupd(msk) (S(sigma') sep Phi(v)), $
then $R tack.r twp_msk e post(Phi)$. We reserve the permissions needed to restore the mask, use the guard to establish reducibility, and justify each possible outcome through the supplied update. Since the residual is a value and there are no child obligations, no further program steps need to be justified. Weakening gives the corresponding partial specification.

== Invariant access at physically atomic steps <atomic-access>

For the shared bit in @resources, the proof of a store obtains ownership by opening the invariant and must restore the invariant before execution can proceed to another step. We call an expression $e$ *physically atomic* if it is a non-value and every transition leaves a value in the selected thread, possibly spawning children. This definition also includes stuck expressions, since they have no transitions. Safety of an atomic instruction is still a separate obligation established by its weakest precondition.

To derive #rule-name[wp-atomic] in @fig-wp-rules, we compose the opening update with the initial update of $F$, moving from $msk$ through $msf$ to $emptyset$. After the physical step, the main residual is a value, so its defining equation exposes the closing update in the postcondition immediately. This allows us to compose the return update from $emptyset$ to $msf$ with the update restoring $msk$, framing the new state interpretation and the child judgments throughout. Without physical atomicity, the residual might still have several steps to execute before providing its postcondition, leaving the proof without the resources needed to restore the invariant at the end of the current step.

From $inv(I,ns)$ at the full mask, we open the invariant using #rule-name[inv-access]. Either disjunct of $I$ supplies the ownership required to store $1$. By the store rule of @fig-heap at the smaller mask, the thread receives $d mapsto 1$. This establishes $I$ again, allowing the closing wand to restore the missing permissions. By #rule-name[wp-atomic], the entire store is justified at the full mask. A subsequent read must open the invariant afresh, since the thread has returned the ownership $d mapsto 1$ and another thread may have changed the contents of the cell before the next opening.

== Adequacy for thread-pool safety and strong termination <adequacy>

The abstract laws of updates alone give us no witness of a valid resource. We work in $A=asrt(M)$ for adequacy and assume the concrete interpretation of fancy updates from @fig-world.
$ fupd(msk,msf) P = W_msk wand upd (W_msf sep P). $
By supplying world satisfaction and the permissions for the initial mask, we obtain a basic update. The semantics in @fig-bi provides a valid resource satisfying the result of this update, while retaining compatibility with the resources held in its frame.

Both adequacy theorems start with a single valid resource that supplies world satisfaction at the full mask, the initial state interpretation and the main thread's closed specification. For a predicate $phi$ on results, write
$ init(bothwp,e,sigma,phi) quad "iff" quad exists r. med Valid(r) and
    r ⊨ (W_top sep S(sigma) sep bothwp_top e post(v. med pure(phi(v)))). $

#theorem[Safety of the pool][
  If $init(wp,e,sigma,phi)$ holds, every thread in every configuration reachable from $([e],sigma)$ in finitely many pool steps is either a value or reducible in the current state. Whenever the head is a value $v$, we have $phi(v)$.
]
#proof Maintain a valid resource satisfying $W_top$, one state interpretation and a separating product of program judgments for all threads, with $forkpost$ as the postcondition of every thread except the head. For any selected non-value thread, supply $S(sigma)$ to its wand and frame the judgments for all other threads through both updates. The first update establishes reducibility. For any transition, the second restores $W_top$ and the state interpretation of the new state, together with judgments for the main residual of the selected thread and each of its newly spawned children. Induction on reachability therefore preserves the separating product of judgments. When the head of the pool is a value, unfolding its judgment establishes the required result predicate $phi(v)$. #qed

Termination must account even for threads that have yet to be spawned. We express termination through *accessibility* under the pool transition relation. Accessibility is defined inductively, with a configuration accessible if all its immediate successors are accessible.

#theorem[Strong termination][
  If $init(twp,e,sigma,phi)$ holds, the safety and result conclusions above hold, and $([e],sigma)$ is accessible under pool steps.
]
#proof
Safety follows from $mu F <= nu F$. For termination, we introduce a least fixed point $termpool$ on lists of threads annotated with their postconditions, requiring the proof to restore the shared state after every pool step. Its central property is the ability to combine two such obligations.
$ termpool(L) sep termpool(R) tack.r termpool(L cat R). $
An induction on the left pool alone does not suffice, since a step in $R$ leaves $L$ unchanged and gives us no smaller left pool to which the induction hypothesis applies. We prove the property by nesting a strong induction on $R$ within a strong induction on $L$, retaining the unfolded premise of the left pool across every step of the right pool.

Induction on $twp$ then gives $twp_top e post(Phi) tack.r termpool([(e,Phi)])$. In the non-value case, the append property combines the termination obligations for the main residual and all its newly spawned children into one pool obligation. Finally, induction on $termpool$ in the presence of $W_top sep S(sigma)$ establishes accessibility of the corresponding configuration. The three arguments are given in @termination.
#qed

Safety concerns every thread, although the result guarantee observes only the main thread's return value. Strong termination rules out infinite runs even under an unfair scheduler. Partial correctness still applies to a loop that may retry forever.

We have so far assumed that every procedure specification used in a proof has already been established. That assumption becomes difficult to maintain when a procedure passes itself to a library as an argument.
