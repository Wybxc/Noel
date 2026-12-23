#import "layout.typ": *
#import "symbols.typ": *

= Weakest preconditions for concurrent programs <program>
#let forkpost = $Phi_"f"$
#let fs = $arrow(e)_"f"$
#let cat = math.class("binary", $plus.double$)
#let termpool = $cal(T)$

The worker uses a weakest precondition as an assertion about the resources in hand. Its force as a program specification comes from what those resources let us prove about the next step of the machine.

Consider a loop $ell$ that steps back to itself and a load from an unallocated cell. In isolation neither expression ever produces a value, so a postcondition on return values tells us nothing about either one. A safety specification should accept the loop and reject the stuck load. A termination specification should reject both.

== Two fixed points on a deterministic machine <pure-programs>

Strip away concurrency, mutable state, and ghost updates. On a deterministic machine with a single state, every expression is a value, has a unique successor, or is stuck. For a postcondition $Phi$, let $J(e,Phi)$ be the assertion we require of a caller before running $e$. A value must satisfy $Phi$, a step hands the obligation to its successor, and no caller can justify a stuck instruction. Writing $e'$ for the unique successor in the middle case, we obtain
$ J(v,Phi)=Phi(v), quad J(e,Phi)=J(e',Phi), quad J(e_"stuck",Phi)=fls. $

On any terminating computation, the three equations determine $J$ uniquely. At the loop $ell$, however, the middle equation reduces to $J(ell,Phi)=J(ell,Phi)$, which every assertion solves. Taking the greatest fixed point assigns $tru$ to the loop, matching a safety specification that constrains the return value only if the program returns. Taking the least fixed point assigns $fls$, matching Dijkstra's terminating weakest precondition @fixed. Both choices reject stuck instructions.

Matsushita uses the same pair of fixed points for partial and total correctness in a non-step-indexed separation logic @matsushita[ch. 1, Eq. (1.10)]. Carrying that idea over to the worker means confronting a shared heap that other threads can rewrite before our next instruction.

== Shared state and persistence under interference <state>

Fix types $Expr$, $Val$, and $State$, along with an injection of values into expressions and a partial inverse defined exactly on its image. We leave the injection implicit. Values cannot step, and we write $red(e,sigma)$ when $e$ can take a step in state $sigma$.

Nondeterminism splits the step obligation in two. Requiring only that we can justify every successor would admit a stuck load, since there are no successors to check. Requiring only one good successor would admit a coin toss whose other branch gets stuck. A safe non-value must therefore be reducible, and the proof must cover every transition it can take.

Now consider a thread about to load from a cell it owns in a shared heap. Its local assertion describes only that cell and says nothing about the rest of memory. The scheduler never supplies assertions when it picks a thread to run. Instead, the proof itself maintains a shared assertion $S(sigma)$, the *state interpretation*, connecting the logical view of memory to the physical state $sigma$. Combining ownership of the cell with $S(sigma)$ determines what value the load will read. Restoring $S(sigma')$ for the state actually reached lets the next scheduled thread reason in the same way.

To see how a permission survives interference, consider the heap model of @heap. The state interpretation $S$ carries authority over the entire heap, including our cell. Between two steps of our thread, other verified threads may run and advance the state to some new $sigma''$, while our thread's local permission remains available as a frame. When our thread is scheduled again, it accepts a fresh $S(sigma'')$ for any state $sigma''$ compatible with that permission. Together, permission and authority tell us that the cell still holds the expected value, however much the rest of the heap may have changed.

== Forking threads and dividing obligations <fork>

A thread step $(e,sigma) step (e',sigma',fs)$ produces a residual expression $e'$, a new state $sigma'$, and a finite list $fs$ of newly created threads. Ordinary instructions leave $fs$ empty. Writing $cat$ for concatenation, a thread pool steps by advancing one thread in place and appending its children at the end.
#align(center, infer(
  $(e,sigma) step (e',sigma',fs)$,
  $(T_1 cat [e] cat T_2,sigma) poolstep (T_1 cat [e'] cat T_2 cat fs,sigma').$,
))
Because the selected thread keeps its position, the head of the pool remains the main thread even after it has returned a value.

Forking places an immediate obligation on the parent. Fix a single postcondition $forkpost : Val -> A$ for all children. Together, $S$ and $forkpost$ form the *world* of the program logic. If $X(msk,e,Phi)$ is a candidate assertion for running $e$ at mask $msk$ with postcondition $Phi$, each child starts at the full mask $top$ and the list $fs$ requires the separating product
$ bigast_(a in fs) X(top,a,forkpost) = bigast_(i=1)^n X(top,e_i,forkpost)
  quad "for" quad fs=[e_1,dots,e_n]. $
The empty product is $emp$. Because the product counts occurrences, spawning two copies of the same code creates two separate obligations. If both children require exclusive ownership of the same cell, the parent cannot justify the fork. The parent does not automatically receive a child's result either, and the main thread can return while children are still running.

== A common transformer for partial and total correctness <transformer>

In the slot proof the worker temporarily lowered its mask to open an invariant around the comparison. We can already account for such changes while leaving the implementation of masked updates abstract. The rules in this section assume only a complete BI $A$ with masked updates satisfying same-mask introduction, monotonicity, composition, framing, and the mask laws in @fig-masks. Adequacy requires the additional concrete interpretation stated in @adequacy, and @invariants constructs that implementation from an invariant registry.

A *query* $q=(msk,e,Phi)$ packages the mask, expression, and postcondition we want to prove. Families $X$ assigning an assertion to each query are ordered pointwise as in @assertions. A one-step transformer $F$ takes a family $X$ for the residual programs and tells us what must hold right now. Its treatment of state, masks, and forks follows Iris @iris[Fig. 14 and §7.3].

Consider the assertion $F(X)(msk,e,Phi)$. At a value $v$, no physical step occurs, so the proof may use a same-mask update to establish $Phi(v)$. At a non-value $e$, the proof quantifies over the current state $sigma$ and takes $S(sigma)$ as input through a wand. An update from $msk$ to $emptyset$ allows us to open the invariants we need.

From the resources now available we must show that $e$ is reducible in $sigma$. We must also explain how to handle every transition $(e,sigma) step (e',sigma',fs)$ the machine could take. Since both obligations draw on the same resources, we combine them with ordinary conjunction $and$.

For each possible transition, the proof closes the invariants again by updating the mask from $emptyset$ back to $msk$. We owe the new state interpretation $S(sigma')$, a judgment for the residual expression $e'$ at mask $msk$, and a judgment for each child in $fs$. This time we must divide the resources among all three obligations. The separating conjunction $sep$ is where a parent hands its children the resources they need.

#formal(<fig-step>)[The one-step transformer and its least and greatest fixed points. Only the non-value clause uses the transition relation. Products over $fs$ count occurrences.][
  $ X, F(X) : mask times Expr times (Val -> A) -> A $
  *Values* $(v in Val)$
  $ F(X)(msk,v,Phi) eqdef fupd(msk) Phi(v) $
  *Non-values* $(e in.not Val)$
  $ &F(X)(msk,e,Phi) eqdef forall sigma. med S(sigma) wand fupd(msk,emptyset) paren.l pure(red(e,sigma)) and \
    &quad forall e',sigma',fs. med pure((e,sigma) step (e',sigma',fs)) => \
    &quad fupd(emptyset,msk) paren.l S(sigma') sep X(msk,e',Phi) sep bigast_(a in fs) X(top,a,forkpost) paren.r paren.r $
  *Weakest preconditions*
  $ wp_msk e post(Phi) eqdef (nu F)(msk,e,Phi) quad quad twp_msk e post(Phi) eqdef (mu F)(msk,e,Phi) $
]

In @fig-step, the antecedents of the wand and the implication are independent of $X$, and every occurrence of $X$ in their consequents is positive, including inside the product over children, which is monotone by induction on the list. Thus $F$ is monotone. Its greatest fixed point $wp$ and least fixed point $twp$ both unfold to the same clauses, with
$ twp_msk e post(Phi) tack.r wp_msk e post(Phi). $
The choice of fixed point applies to every descendant. A main thread that forks a divergent child and immediately returns may satisfy the partial judgment, yet it fails the total one.

Setting $S=emp$, interpreting every update as the identity, and returning to a deterministic machine without children recovers the equations of @pure-programs. In the full model a value still takes no step, but the proof may use a ghost update to establish $Phi(v)$.

== Structural rules and primitive steps <rules>

#formal(<fig-wp-rules>)[Program rules for $J=wp$ and $J=twp$. In #rule-name[wp-pure] and #rule-name[wp-fork], $e$ is a non-value and the indicated transition must be unique. In #rule-name[wp-bind], $K$ is an evaluation context.][
  #named-rules(
    ("wp-val", $J_msk thin v post(Phi) both fupd(msk) Phi(v)$),
    ("wp-pure", $forall sigma. med (e,sigma) step (e',sigma,[])$, $J_msk thin e' post(Phi) tack.r J_msk thin e post(Phi)$),
    ("wp-fork", $forall sigma. med (e,sigma) step (v,sigma,[a])$, $J_top thin a post(forkpost) tack.r J_msk thin e post(r. med pure(r=v))$),
    ("wp-post-frame", $forall v. med Phi(v) sep R tack.r Psi(v)$, $J_msk thin e post(Phi) sep R tack.r J_msk thin e post(Psi)$),
    ("wp-wand", $J_msk thin e post(Phi) sep (forall v. med Phi(v) wand Psi(v)) tack.r J_msk thin e post(Psi)$),
    ("wp-bind", $J_msk thin e post(v. med J_msk thin K[v] post(Phi)) tack.r J_msk thin K[e] post(Phi)$),
  )
]

Every rule in @fig-wp-rules holds for $J=wp$ and for $J=twp$, provided we use the same judgment throughout a rule. At a value, the defining equation allows a same-mask update before establishing the postcondition, and introducing that update gives the usual return rule.

Pure steps and forks follow by unfolding once. A pure step has the unique outcome $(e',sigma,[])$ from $(e,sigma)$ in every state $sigma$. Lowering the mask from $msk$ to $emptyset$ leaves us holding permission to restore $msk$. Existence of the transition gives reducibility, uniqueness leaves a single outcome to check, and in that outcome we return the unchanged state interpretation together with the given residual judgment. For a fork with unique outcome $(v,sigma,[a])$, the same reasoning hands the given judgment to the child and discharges the parent through the value rule.

*Preserving a frame.* Suppose we call a function while retaining ownership of a private cell. That cell must stay available to the caller even if the callee spawns children. Rule #rule-name[wp-post-frame] states the general principle by letting the caller combine a frame $R$ with the result $Phi(v)$ to derive $Psi(v)$. Taking $R=emp$ gives monotonicity in the postcondition, and choosing $Psi(v)=Phi(v) sep R$ gives the usual frame rule. Choosing $R=forall v. med Phi(v) wand Psi(v)$ yields #rule-name[wp-wand], where the caller supplies one resource before the call and can spend it differently for each possible result.

We can prove the result for both judgments by inspecting a single application of $F$. For any frame $R'$, relate two queries with the same expression and mask whenever their postconditions satisfy the premise of #rule-name[wp-post-frame] for $R'$. Suppose $X$ and $Y$ respect this relation for every frame $R'$, meaning that whenever two queries are related at $R'$, $X$ at the first query together with $R'$ entails $Y$ at the second.

Fix two queries related at $R$. At a value, we frame $R$ into the same-mask update and apply the premise. At a non-value, we frame $R$ across both updates and apply the hypothesis at $R$ to the main residual, while applying the same hypothesis at $emp$ to each child's query paired with itself. Thus $F(X)$ and $F(Y)$ respect the relation for every frame without duplicating $R$.

The order-theoretic lemma in @frames lifts this one-step argument to both extremal fixed points and connects it to the frame-preserving core of a predicate transformer @fsl[§6.1]. The frame may also depend on parameters $g$ known before the call. At each $g$, the same argument relates $Phi(g,dot)$ and $Psi(g,dot)$ using $R(g)$.

*Evaluation contexts.* In the worker, the value returned by the comparison determines which branch runs next. To justify such sequencing, let $K$ be a context that maps non-values to non-values and lifts every step of its hole with the same state change and the same children. Whenever the hole is a non-value, every step of $K[e]$ must also arise in this way. That reflection property rules out extra transitions that a proof about the hole would miss.

For #rule-name[wp-bind] in the partial case, set $Psi(v)=wp_msk K[v] post(Phi)$ and enlarge the family $wp$ by allowing $wp_msk a post(Psi)$ as an alternative at each query $(msk,K[a],Phi)$. The original alternatives satisfy their one-step obligations by monotonicity. For a new alternative, if $a$ is a value then it unfolds to a same-mask update of the desired judgment, which we absorb by composing updates. Otherwise, lifting a step of $a$ gives progress, and reflecting an arbitrary step of $K[a]$ reduces it to a step at the hole. The main residual is covered by one of the new alternatives and the children by the original ones. The enlarged family is therefore post-fixed, and coinduction yields the rule.

For total correctness the direction of the argument reverses. Define $Psi$ using $twp$ and strengthen the family at each query $(msk,a,Psi)$ by conjoining $twp_msk K[a] post(Phi)$. A one-step proof for the strengthened family entails the original conjunct by monotonicity. To establish the added conjunct, we compose updates in the value case. In the non-value case, lifting gives progress and reflection reduces each step to the hole, where the strengthened conjunct covers the main residual and the original judgments cover the children. The strengthened family is pre-fixed, so induction proves the total rule.

*Lifting a primitive instruction.* Let $e$ be a non-value and let $R$ describe the caller's resources. Suppose $S(sigma) sep R$ entails a pure guard $G(sigma)$ that guarantees reducibility. Whenever the guard holds, require every transition to return a value $v$ with no children and to satisfy
$ S(sigma) sep R tack.r fupd(msk) (S(sigma') sep Phi(v)). $
Then $R tack.r twp_msk e post(Phi)$. We reserve permission to restore the mask, deduce reducibility from the guard, and apply the displayed update and the value rule to each outcome. The partial specification follows by weakening. For a load, the guard says that the address is bound to the claimed value in the current heap.

== Adequacy for thread pools <adequacy>

Everything proved so far relies only on the abstract update laws, which relate assertions inside the logic. Concluding that a running thread can actually take a step requires realizing a logical update at a valid resource. That is where we pass to a concrete model.

Take $A=asrt(M)$ and suppose an assertion $W_msk$ describes the shared resources associated with mask $msk$. We require the interpretation
$ fupd(msk,msf) P = W_msk wand upd (W_msf sep P). $
Supplying $W_msk$ to the wand exposes a basic update whose definition in @fig-bi produces a valid resource satisfying the result while preserving any compatible frame. The abstract composition laws alone give us no such witness. We construct $W_msk$ from the invariant registry in @satisfaction.

Both adequacy theorems start from a single thread $e$ in state $sigma$. For $J$ equal to the indicated judgment and $phi$ an ordinary predicate on return values, assume
$ exists r. med Valid(r) and r ⊨ (W_top sep S(sigma) sep J_top thin e post(v. med pure(phi(v)))). $
This premise requires a joint initialization of the resources for the invariant model, the state interpretation, and the program proof.

#theorem[Safety of the pool][
  Under the initialization premise for $J=wp$, every thread in every configuration reachable from $([e],sigma)$ in finitely many pool steps is either a value or reducible in the current state. Whenever the head is a value $v$, we have $phi(v)$.
]
#proof Maintain a valid resource satisfying $W_top$, a single state interpretation, and a separating product of judgments at $top$, one per thread. The head keeps the original postcondition and the other threads have postcondition $forkpost$. The initialization premise gives precisely this assertion for a singleton pool.

For a scheduled step, split the product at the selected thread. Supply the shared state interpretation and realize the first update, framing the resources of all the other threads. The universal clause applies to the scheduled transition. Realizing the second update restores $W_top$ and the new state interpretation, replaces the judgment for the selected thread, and adds a judgment for every appended child. Induction on reachability extends this invariant to every reachable configuration.

To check a particular non-value in such a configuration, we need only the first update, which establishes reducibility. We may use the original witness afresh for each thread we check. If the head is a value, its same-mask update gives the pure result $phi(v)$. #qed

Total correctness must also account for threads that do not yet exist. A running thread can create new ones, and each step can change the state seen by all the others. We call a configuration *accessible* if all of its immediate successors are accessible, interpreting this definition inductively. Accessibility rules out infinite executions without requiring a common finite bound on their lengths.

#theorem[Strong termination][
  Under the initialization premise for $J=twp$, the safety and result conclusions above hold, and $([e],sigma)$ is accessible under pool steps.
]
#proof Safety follows from $mu F <= nu F$. For termination, we use an auxiliary least fixed point $termpool$ on pools annotated with their postconditions. It requires the shared state to be restored after every possible pool step, with $termpool$ established for the successor. The property that lets us handle a fork is
$ termpool(L) sep termpool(R) tack.r termpool(L cat R). $
A step in either part leaves the other part available as a frame. Nested induction on the two pool assertions makes this argument valid for arbitrary interleavings, including steps that append children.

Induction on $twp$ gives $twp_top e post(Phi) tack.r termpool([(e,Phi)])$. The append property combines the induction hypotheses for the main residual and all its children. Finally, in the presence of $W_top sep S(sigma)$, induction on $termpool$ establishes accessibility of the underlying configuration. @termination gives the definition and all three induction arguments. #qed

Strong termination quantifies over unfair schedules as well as fair ones. The safety theorem remains useful for programs such as retry loops, where a competing thread may repeatedly prevent the current thread from completing.
