#import "layout.typ": *
#import "symbols.typ": *

= Weakest preconditions for concurrent programs <program>
#let forkpost = $Phi_"f"$
#let fs = $arrow(e)_"f"$
#let cat = math.class("binary", $plus.double$)
#let termpool = $cal(T)$

At the call site the worker uses a weakest precondition as an assertion about the resources it owns. To justify that use we need to relate the assertion to what the machine can do next. We start with the simplest machine on which partial and total correctness disagree, then add the features needed for the worker proof.

== Weakest preconditions as fixed points <pure-programs>

Take a deterministic machine with a single state, no fork and no logical updates. Each expression is a value, has a unique successor, or is stuck. For a postcondition $Phi$, let $J(e,Phi)$ be the assertion we require of a caller. A value must meet the postcondition, a step passes the obligation on to the successor, and no caller can justify a stuck expression. Thus, when $e$ steps to $e'$,
$ J(v,Phi)=Phi(v), quad J(e,Phi)=J(e',Phi), quad J(e_"stuck",Phi)=fls. $

These equations determine $J$ uniquely on any computation that terminates. For a loop $ell$ whose only step returns to $ell$, however, the middle equation reduces to $J(ell,Phi)=J(ell,Phi)$. Every assertion solves this component. Choosing the greatest solution gives $tru$ at the loop, as befits a specification that requires safety and constrains the result only on return. Choosing the least solution gives $fls$, as in Dijkstra's terminating weakest precondition @fixed. Both choices reject stuck instructions.

Matsushita uses the same idea for partial and total correctness in a non-step-indexed separation logic @matsushita[ch. 1, Eq. (1.10)]. To carry it over to the worker, we have to account for the fact that another thread can change the state before our next instruction.

== Progress in a shared, nondeterministic state <state>

Fix types $Expr$, $Val$ and $State$, together with an injection of values into expressions and a partial inverse defined exactly on its image. We leave the injection implicit. Values cannot step. We write $red(e,sigma)$ when the expression $e$ can take a step in state $sigma$.

A single obligation to establish the postcondition for every successor would admit a stuck load, since there are no successors to check. Requiring one good successor would admit a coin toss whose other branch gets stuck. A safe non-value must therefore be reducible, and the proof must cover every possible step.

A thread's local resources may describe only a small part of memory. To reason about a scheduled step, we combine them with a shared assertion $S(sigma)$, the *state interpretation*. For a load, ownership of a cell together with $S(sigma)$ determines what value the thread will read. Restoring $S(sigma')$ for the state actually reached lets the next scheduled thread reason in the same way. The first thread can retain its cell even while other threads change the rest of the heap.

== Thread creation and the obligations of a parent <fork>

A thread step $(e,sigma) step (e',sigma',fs)$ produces a residual expression $e'$, a new state $sigma'$ and a finite list $fs$ of new threads. The list is empty for an ordinary instruction. Writing $cat$ for concatenation, the scheduling rule for a thread pool is
#align(center, infer(
  $(e,sigma) step (e',sigma',fs)$,
  $(T_1 cat [e] cat T_2,sigma) poolstep (T_1 cat [e'] cat T_2 cat fs,sigma').$,
))
The selected thread keeps its position and the new threads are appended to the pool. In particular, the head remains the main thread, even after it has returned a value.

The parent must justify each new thread with resources available at the fork. To express this obligation, fix a postcondition $forkpost : Val -> A$ for all children. Together, $S$ and $forkpost$ form the *world* of the program logic. If $X(msk,e,Phi)$ is a candidate assertion for running $e$ at mask $msk$ with postcondition $Phi$, the children start at the full mask $top$ and require the separating product
$ bigast_(a in fs) X(top,a,forkpost) = bigast_(i=1)^n X(top,e_i,forkpost)
  quad "for" quad fs=[e_1,dots,e_n]. $
The empty product is $emp$. Two occurrences of the same code incur two separate obligations. For instance, if both children require exclusive ownership of the same cell, the parent cannot justify the fork. Nor does the parent automatically receive the children's results. The main thread can return while they are still running.

== A common transformer for partial and total correctness <transformer>

In the slot proof we temporarily changed the mask to use the invariant around the comparison. To define weakest preconditions we need to know how such updates compose and how they interact with a frame. We can leave their implementation open. Throughout the construction of the rules we assume a complete BI $A$ with masked updates satisfying same-mask introduction, monotonicity, composition, framing and the mask laws in @fig-masks. Adequacy will require a concrete interpretation of the updates. We state that additional hypothesis in @adequacy and construct an instance in @invariants.

#formal(<fig-step>)[The one-step transformer and its extremal fixed points. Only the non-value clause invokes the transition relation. Products over $fs$ count occurrences.][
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

A *query* $q=(msk,e,Phi)$ specifies the judgment we want to prove. A family $X$ assigns an assertion to each query. We order such families pointwise as in @assertions. The one-step transformer $F$ uses $X$ for the residual programs and tells us what is required now. Its treatment of state, masks and forks follows Iris @iris[Fig. 14 and §7.3].

At a value, the first clause of @fig-step allows a same-mask update to establish $Phi(v)$. There is no physical step in this case. For a non-value, the wand takes the current state interpretation as input. An update from $msk$ to $emptyset$ permits the proof to use the available invariants before establishing reducibility and considering the possible transitions. For every transition the proof must restore $msk$ and provide the new state interpretation, the judgment for the main residual and the judgments for the children.

Notice where the two conjunctions occur. Reducibility and the universal assertion about transitions are two tests on the same resources, so we combine them with $and$. After a step the residual threads can run independently. Their obligations, along with the new state interpretation, are combined with $sep$. This is the point at which the parent gives up the resources needed by its children.

The antecedents of the wand and the implication are independent of $X$. All occurrences of $X$ in their consequents are positive, including those in the product over children, which is monotone by induction on the list. Thus $F$ is monotone. Its greatest and least fixed points both unfold to the same clauses, and
$ twp_msk e post(Phi) tack.r wp_msk e post(Phi). $
The choice of fixed point applies to every descendant. A main thread that forks a divergent child and immediately returns may satisfy the partial judgment, but it fails the total one.

Taking $S=emp$, interpreting every update as the identity and returning to a deterministic machine without children gives exactly the equations of @pure-programs. In the general case even the value clause can perform a ghost update, which is why $Phi(v)$ alone would be too restrictive.

== Framing and sequencing for both judgments <rules>

#formal(<fig-wp-rules>)[Rules for $J=wp$ and $J=twp$. In #rule-name[wp-pure] and #rule-name[wp-fork], $e$ is a non-value and the indicated transition must be unique. In #rule-name[wp-bind], $K$ is an evaluation context.][
  #named-rules(
    ("wp-val", $J_msk thin v post(Phi) both fupd(msk) Phi(v)$),
    ("wp-pure", $forall sigma. med (e,sigma) step (e',sigma,[])$, $J_msk thin e' post(Phi) tack.r J_msk thin e post(Phi)$),
    ("wp-fork", $forall sigma. med (e,sigma) step (v,sigma,[a])$, $J_top thin a post(forkpost) tack.r J_msk thin e post(r. med pure(r=v))$),
    ("wp-post-frame", $forall v. med Phi(v) sep R tack.r Psi(v)$, $J_msk thin e post(Phi) sep R tack.r J_msk thin e post(Psi)$),
    ("wp-wand", $J_msk thin e post(Phi) sep (forall v. med Phi(v) wand Psi(v)) tack.r J_msk thin e post(Psi)$),
    ("wp-bind", $J_msk thin e post(v. med J_msk thin K[v] post(Phi)) tack.r J_msk thin K[e] post(Phi)$),
  )
]

In @fig-wp-rules we can take $J$ to be either weakest precondition, provided we use the same one throughout a rule. For a value, the defining equation permits a same-mask update before establishing the postcondition. Introducing that update gives the usual return rule.

A pure step has the unique outcome $(e',sigma,[])$ from $(e,sigma)$ in every state $sigma$. As we change the mask to $emptyset$, we reserve the permission to restore $msk$. The existence of the step establishes reducibility. By uniqueness we have only one outcome to consider, and for that outcome we can return the unchanged state interpretation with the given residual judgment. The same argument for a fork with outcome $(v,sigma,[a])$ assigns the given judgment to the child. The parent meets its obligation by the value rule.

*Preserving a frame.* Suppose we call a function while retaining ownership of a private cell. The cell must remain available to the caller even if the function spawns children. More generally, #rule-name[wp-post-frame] allows the caller to combine a frame $R$ with the result assertion $Phi(v)$ to establish $Psi(v)$. Taking $R=emp$ gives monotonicity in the postcondition, and choosing $Psi(v)=Phi(v) sep R$ gives the usual frame rule. Taking $R=forall v. med Phi(v) wand Psi(v)$ gives #rule-name[wp-wand]. The caller supplies one resource before the call and can use it differently for each possible result.

The key to proving the rule for *both* judgments is to consider just one application of $F$. Relate two queries with the same expression and mask whenever their postconditions satisfy the premise of #rule-name[wp-post-frame] for $R$. Suppose $X$ and $Y$ respect this relation, in the sense that $X$ at the first query, together with $R$, entails $Y$ at the second. At a value we can frame $R$ into the update and apply the premise. At a non-value we frame $R$ across both updates and use it at the main residual. Each child's query is related to itself with frame $emp$. Thus $F(X)$ and $F(Y)$ respect the same relation, without duplicating $R$.

@frames proves the order-theoretic lemma that lifts this argument to both extremal fixed points. It also relates the result to the frame-preserving core of a predicate transformer @fsl[§6.1]. The frame may depend on parameters $g$ known before the call. At each $g$ the same argument relates the postconditions $Phi(g,dot)$ and $Psi(g,dot)$ using the frame $R(g)$.

*Evaluation contexts.* In the worker, the value returned by the comparison determines which branch runs next. To justify such sequencing, let $K$ be a context that takes non-values to non-values and lifts each step of its hole with the same state change and the same children. As long as the hole is a non-value, every step of $K[e]$ must also arise in this way. This reflection property rules out additional transitions that a proof about the hole would miss.

For #rule-name[wp-bind] in the partial case put $Psi(v)=wp_msk K[v] post(Phi)$. Enlarge the family $wp$ by allowing $wp_msk a post(Psi)$ as an alternative at each query $(msk,K[a],Phi)$. The original alternatives meet their one-step obligations by monotonicity. If $a$ is a value, the new alternative is a same-mask update of the desired judgment, which we can absorb by composing updates. Otherwise, lifting a step gives progress and reflecting an arbitrary step reduces it to a step at the hole. The main residual is covered by one of the new alternatives and the children by the original ones. The enlarged family is therefore post-fixed, and coinduction yields the rule.

For total correctness define $Psi$ using $twp$. This time strengthen the family at each query $(msk,a,Psi)$ by conjoining $twp_msk K[a] post(Phi)$. A one-step proof for the strengthened family implies the original conjunct by monotonicity. To establish the added conjunct we compose updates in the value case. In the non-value case we use the strengthened conjunct on the residual at the hole and the original judgments on the children. The family is pre-fixed, so induction proves the total rule.

*Lifting a primitive instruction.* Let $e$ be a non-value and let $R$ describe the resources supplied by the caller. Suppose $S(sigma) sep R$ entails a pure guard $G(sigma)$ that ensures reducibility. Whenever the guard holds, require every transition to return a value $v$ with no children and to satisfy
$ S(sigma) sep R tack.r fupd(msk) (S(sigma') sep Phi(v)). $
Then $R tack.r twp_msk e post(Phi)$. We reserve the permission to restore the mask, establish reducibility from the guard, and apply the displayed update and the value rule to each outcome. The partial specification follows by weakening. For a load, for instance, the guard will say that the address is bound to the claimed value in the current heap.

== Adequacy for thread pools <adequacy>

The rules so far relate assertions to one another. To conclude that a running thread can take a step, we must be able to realize a logical update at a valid resource. This is where we use a concrete model.

Take $A=asrt(M)$ and suppose an assertion $W_msk$ describes the shared resources associated with mask $msk$. We require the interpretation
$ fupd(msk,msf) P = W_msk wand upd (W_msf sep P). $
Supplying $W_msk$ to the wand exposes a basic update. Its definition in @fig-bi gives a valid resource satisfying the result while preserving any compatible frame. The abstract laws for composing updates alone would not supply that witness. We construct $W_msk$ from the invariant registry in @satisfaction.

Both adequacy theorems start from a single thread $e$ in state $sigma$. For $J$ equal to the indicated judgment and $phi$ an ordinary predicate on return values, assume
$ exists r. med Valid(r) and r ⊨ (W_top sep S(sigma) sep J_top thin e post(v. med pure(phi(v)))). $
This premise requires a joint initialization of the resources for the model and for the program proof.

#theorem[Safety of the pool][
  Under the initialization premise for $J=wp$, every thread in every configuration reachable from $([e],sigma)$ in finitely many pool steps is either a value or reducible in the current state. Whenever the head is a value $v$, we have $phi(v)$.
]
#proof Maintain a valid resource satisfying $W_top$, a single state interpretation, and a separating product of judgments at $top$, one per thread. The head keeps the original postcondition and the other threads have postcondition $forkpost$. The initialization premise gives precisely this assertion for a singleton pool.

For a scheduled step, split the product at the selected thread. Supply the shared state interpretation and realize the first update, framing the resources of all the other threads. The universal clause applies to the scheduled transition. Realizing the second update restores the shared resources with the new state interpretation, replaces the judgment for the selected thread and adds a judgment for every appended child. Induction on reachability now gives the assertion for every reachable configuration.

To check a particular non-value in such a configuration we need only the first update, which establishes reducibility. We may use the original witness afresh for each thread we check. If the head is a value, its same-mask update gives the pure result $phi(v)$. #qed

A proof of total correctness must also account for threads that do not yet exist. A running thread can create new ones, and each step can change the state seen by all the others. We call a configuration *accessible* if all of its immediate successors are accessible, interpreting this definition inductively. Accessibility rules out infinite executions without requiring a common finite bound on their lengths.

#theorem[Strong termination][
  Under the initialization premise for $J=twp$, the safety and result conclusions above hold, and $([e],sigma)$ is accessible under pool steps.
]
#proof Safety follows from $mu F <= nu F$. For termination we use an auxiliary least fixed point $termpool$ on pools annotated with their postconditions. It requires the shared state to be restored after every possible pool step, with $termpool$ established for the successor. Its crucial property is
$ termpool(L) sep termpool(R) tack.r termpool(L cat R). $
A step in either part leaves the other part available as a frame. Nested induction on the two pool assertions makes this argument valid for arbitrary interleavings, including steps that append children.

Induction on $twp$ gives $twp_top e post(Phi) tack.r termpool([(e,Phi)])$. The append property combines the induction hypotheses for the main residual and all its children. Finally, in the presence of $W_top sep S(sigma)$, induction on $termpool$ establishes accessibility of the underlying configuration. @termination gives the definition and all three induction arguments. #qed

Strong termination quantifies over unfair schedules as well as fair ones. The safety theorem remains useful for programs such as retry loops, where a competing thread may repeatedly prevent the current thread from completing.
