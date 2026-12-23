#import "layout.typ": *
#import "symbols.typ": *

= Concurrent program logic <program>
#let forkpost = $Phi_"f"$
#let fs = $arrow(e)_"f"$
#let carries = math.class("relation", math.attach($<=$, br: $D$))
#let cat = math.class("binary", $plus.double$)
#let termpool = $cal(T)$

== Pure computation <pure-programs>

What must hold now to ensure that a program meets a given postcondition? In Dijkstra's predicate-transformer semantics @fixed, a weakest precondition includes termination. For an indefinitely running server we might instead ask that every finite execution be safe, with the postcondition required whenever the server returns. We will construct both predicates.

Start with a deterministic machine, one state, no fork and no logical updates. Assume that each expression is a value, has a unique next instruction, or is stuck. For a postcondition $Phi$ write $J(e,Phi)$ for the answer. There are only three equations,
$ J(v,Phi)=Phi(v), quad J(e,Phi)=J(e',Phi), quad J(e_"stuck",Phi)=fls, $
where the middle equation applies to a step from $e$ to $e'$. For an expression that takes two steps to return $v$ the equations determine the answer uniquely. For a loop $ell$ with the sole step $ell -> ell$, the equation is $J(ell,Phi)=J(ell,Phi)$. Every assertion solves this component. The greatest solution gives $tru$ and the least gives $fls$. Neither accepts a stuck instruction.

This use of two fixed points of one equation has a direct precedent in the treatment of partial and total weakest preconditions for non-step-indexed separation logic @matsushita[ch. 1, eq. (1.10)]. We next find the equation appropriate to a machine with shared state, thread creation and the invariant rule of @tour.

== State and nondeterminism <state>

Fix types $Expr$, $Val$ and $State$. There is an injection of values into expressions with a partial inverse defined exactly on its image. We suppress the injection. Values do not step. Write $red(e,sigma)$ if there is at least one machine step from $e$ in state $sigma$. For a non-value there are two demands. There must be such a step, and *each* possible step must have a suitable continuation. A universal quantifier over successors alone accepts a stuck load. An existential quantifier alone accepts a coin toss with a stuck branch.

The proof of a call owns only a local resource. When the scheduler gives the call a turn, it supplies a shared assertion $S(sigma)$, the *state interpretation*. The caller must return $S(sigma')$ for the state the machine actually reaches. For example, an ownership assertion for a single cell can justify reading it because, together with $S(sigma)$, it determines a fact about $sigma$. The state interpretation can then go to a different thread. The proof of the call may retain the cell but cannot count on another turn in the same global state.

== Fork and shared state <fork>

A thread step $(e,sigma) step (e',sigma',fs)$ produces a residual expression, a new state and a finite list of new threads. Empty lists account for ordinary instructions. With $cat$ denoting list concatenation, the scheduling rule is
#align(center, infer(
  $(e,sigma) step (e',sigma',fs)$,
  $(T_1 cat [e] cat T_2,sigma) poolstep (T_1 cat [e'] cat T_2 cat fs,sigma').$,
))
In particular, index zero continues to designate the main thread. A returned value remains in its position. Other threads may continue to run.

Each new thread receives its own proof obligation. Fix once and for all a postcondition $forkpost : Val -> A$ for new threads. A world consists of $S$ and $forkpost$. The product in @fig-step uses the usual list convention. For $fs=[e_1,dots,e_n]$,
$ bigast_(a in fs) X(top,a,forkpost) = bigast_(i=1)^n X(top,e_i,forkpost). $
The empty product is $emp$. Two spawns of the same expression incur two obligations, even when their code is identical. If a worker needs a private cell, its parent must supply that permission at the fork. The parent has no claim to the worker's final result. In the absence of a join mechanism the main thread can return first.

== A single one-step transformer <transformer>

#formal(<fig-step>)[One step and its two fixed points. Products over $fs$ count occurrences.][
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

A query $q=(msk,e,Phi)$ fixes the parameters of one judgment. A candidate interpretation $X$ assigns an assertion in the complete BI $A$ to each query. Order these families pointwise. The operator $F$ takes a candidate for the residual programs and gives the obligation for the current one. Assume the masked updates of @tour, with same-mask introduction, monotonicity, composition, framing and the mask laws given in @invariants. The clauses adapt the state, mask and fork protocol of Iris @iris[Fig. 14 and §7.3].

Read @fig-step by cases. At a value the caller is entitled to its postcondition after a same-mask update. Otherwise, supply the current state interpretation. The first update can use the invariants in $msk$. At the point where the proof faces the machine it has passed to the empty mask. Every possible successor must restore $msk$. The test for progress and the case analysis on successors share their input by additive conjunction. In the output the state, the main residual and the children *split* their input by separating conjunction. Changing either connective would change who can use which resources.

All occurrences of $X$ are positive. In particular the antecedents of the wand and implication are independent of $X$. Induction on the list proves monotonicity of the separating product over children. Thus $F$ is monotone. This justifies taking the two fixed points at the foot of the figure. Both unfold to the same clause with themselves substituted for $X$, and $twp_msk e post(Phi) tack.r wp_msk e post(Phi)$. The choice also governs *every descendant* of a fork. A terminating main thread that immediately forks a divergent child would fail the total judgment. A definition that recurred into partial correctness on children could miss this distinction.

In the pure setting of @pure-programs, take $S=emp$, make every update the identity and restrict the language to steps with no children. These substitutions give exactly the three elementary equations. In general a same-mask update at a value can perform a genuine ghost transition, so the equation for a value retains the update.

== Deriving rules and framing <rules>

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

@fig-wp-rules uses $J$ consistently for either fixed point. Unfolding at a value and introducing a same-mask update gives the return rule. A pure step must exist in every state and have the unique outcome $(e',sigma,[])$ from $(e,sigma)$. For a fork require the same property with outcome $(v,sigma,[a])$.

For a pure step reserve the resources for changing from $msk$ to $emptyset$ and back. Answer the progress test by existence. Uniqueness lets us return the unchanged state interpretation, the given residual and the empty product. For a fork the same argument places the given judgment in the child product. The main residual follows by the value rule.

*Changing postconditions.* The #rule-name[wp-post-frame] rule in @fig-wp-rules carries a single resource $R$ to the postcondition. Taking $R=emp$ gives monotonicity in $Phi$. Taking $Psi(v)=Phi(v) sep R$ yields the frame rule. Taking $R=forall v. med Phi(v) wand Psi(v)$ moves the proof of a postcondition change into the logic. This last version lets the proof spend a resource after it sees the return value.

Here is a common argument for the two fixed points. Let $D(i,j,R)$ be a relation on pairs of queries and a frame. Write $X carries Y$ if $X(i) sep R tack.r Y(j)$ whenever $D(i,j,R)$. The two ways to transpose this condition are
$ I(X)(j) &eqdef exists i,R. med pure(D(i,j,R)) sep X(i) sep R, \
  U(Y)(i) &eqdef forall j,R. med pure(D(i,j,R)) => (R wand Y(j)), \
  I(X) <= Y &quad "iff" quad X carries Y quad "iff" quad X <= U(Y). $
These are the direct and inverse operations of @indexed with a separating product and its right adjoint along each edge.

#lemma[Carrying a frame][
  Suppose $X carries Y$ implies $F(X) carries F(Y)$. Then $nu F carries nu F$ and $mu F carries mu F$.
]
#proof Write $N=nu F$ and $M=mu F$. We have $N carries I(N)$ by reflexivity after transposition. The premise and unfolding give $N carries F(I(N))$. Thus $I(N)$ is post-fixed. Coinduction gives $I(N) <= N$. Dually $U(M) carries M$ yields $F(U(M)) carries M$, so $U(M)$ is pre-fixed. Induction gives $M <= U(M)$. Transpose back in both cases. #qed

For the displayed rule, relate queries with the same expression and mask when their postconditions satisfy its premise. At a value frame $R$ into the update and apply the premise. At a non-value carry it past both updates and use it at the main residual. Each child is related to itself with frame $emp$. Giving the children a further copy of $R$ would invalidate the argument. At parameter $g$ the same proof works with $R(g)$ and postconditions $Phi(g,dot)$ and $Psi(g,dot)$, so a caller can retain a different resource at each index.

*What framing adds.* Quantifying over all possible frames is an established way of enforcing locality @fr. For a predicate transformer $V$, at a fixed expression and mask, put
$ core(V)(Phi) eqdef forall R. med R wand V(lambda v. med Phi(v) sep R). $
This is the order-theoretic instance of the frame-preserving core @fsl[§6.1]. Instantiating at $emp$ gives $core(V) <= V$. For the frame law, combine the supplied frame with the frame quantified by the target. If $U <= V$ already satisfies the frame law, then $U(Phi) sep R tack.r V(lambda v. med Phi(v) sep R)$ for every $R$, so $U <= core(V)$. Thus the core is the greatest frame-preserving refinement in the pointwise order. Both program judgments are fixed by this operation. The argument here needs only predicate transformers and refinement. The general construction in @fsl[Cor. 6.12] compares liftings of monads.

*Evaluation contexts.* A context $K$ takes non-values to non-values. It lifts steps at its hole, retaining the state change and all children. While the hole is a non-value every step of the filled expression must also arise this way. The last clause prevents a new, unchecked alternative. These hypotheses justify #rule-name[wp-bind] in @fig-wp-rules.
To see the coinductive argument, abbreviate the inner postcondition by $Psi(v)=wp_msk K[v] post(Phi)$. Enlarge the family $wp$ by adding, at every query $(msk,K[a],Phi)$, the alternative $wp_msk a post(Psi)$. The old alternatives can step by monotonicity. At a value the added alternative is a same-mask update of the target, which can be absorbed by composing updates in the target equation. At a non-value lift a step for progress and reflect each actual step to the hole. The resulting main obligation is one of the added alternatives, and the children use the old ones. The enlarged family is post-fixed.

For the inductive argument define $Psi$ using $twp$. Restrict the total family at every query $(msk,a,Psi)$ by conjoining $twp_msk K[a] post(Phi)$. The restricted family is pre-fixed. A one-step proof implies the old conjunct by monotonicity. For the new conjunct the value case composes updates as before. The non-value case uses the extra conjunct on the residual of the hole, retaining the old one on children. Induction yields the required entailment.

*Primitive instructions.* A convenient instance of lifting starts with an owned assertion $R$ and a non-value $e$. Suppose $S(sigma) sep R$ entails a pure guard $G(sigma)$ ensuring reducibility. Under the guard require that every step returns a value $v$ with no children and satisfies
$ S(sigma) sep R tack.r fupd(msk) (S(sigma') sep Phi(v)). $
Then $R tack.r twp_msk e post(Phi)$. Indeed, reserve the mask round trip, use the guard to answer progress and discharge each case by the displayed update and the value rule. The partial specification follows by weakening. @linking uses this rule for heap instructions.

== Adequacy <adequacy>

What justifies reading a logical judgment as a prediction about an actual machine? This step uses a model. Take $A=asrt(M)$ and suppose there is an assertion $W_msk$ for the shared resources available at mask $msk$. The masked update must be interpreted by
$ fupd(msk,msf) P = W_msk wand upd (W_msf sep P). $
@invariants constructs this family and proves the laws needed for the rules. For adequacy itself the crucial fact is that supplying $W_msk$ to the wand exposes a basic update. A basic update at a valid resource can be realized by a valid resource, and we can keep any compatible frame throughout. An arbitrary abstract operation satisfying introduction and composition alone would give no such observation principle.

Both adequacy theorems have the same initialization premise. For the indicated $J$, assume
$ exists r. med Valid(r) and r ⊨ (W_top sep S(sigma) sep J_top thin e post(v. med pure(phi(v)))). $
The formula $phi(v)$ here is an ordinary proposition. In particular a client must *initialize* both the model and the judgment.

#theorem[Safety of the pool][
  With $J=wp$, every thread at every configuration reachable from $([e],sigma)$ in finitely many pool steps is a value or is reducible in the current state. If the head is a value $v$, then $phi(v)$.
]
#proof Maintain a valid resource satisfying $W_top$, one state interpretation and a separating product of judgments at $top$, one per thread. The head keeps the original postcondition. The others carry $forkpost$. This holds initially. To simulate a scheduled step, split the product at the selected position. Supply the shared state to that thread and realize the first update with all other threads framed. Specialize the universal clause at the selected transition and realize the second update. We recover the new shared state, a replacement judgment at the same position and a product for exactly the appended threads. This proves preservation by induction on reachability.

At the resulting configuration choose any non-value and perform just the first observation to obtain progress. This proof uses a witness of the maintained assertion and need not produce a successor configuration. If the head is a value, its same-mask update yields the pure result. #qed

A proof of full termination must allow the scheduler to select *any* thread after each step. Proving termination separately on a fixed initial list would miss both interference and the creation of further threads. Call a configuration accessible if all its immediate successors are accessible, interpreting this definition inductively. Accessibility excludes every infinite execution and does not prescribe a common numeric bound on the length of executions.

#theorem[Strong termination][
  With $J=twp$, the safety and result conclusions hold and $([e],sigma)$ is accessible under pool steps.
]
#proof Safety follows from $mu F <= nu F$. For termination annotate each thread by its postcondition, retaining the annotation at a step and assigning $forkpost$ to each child. Write $L$ for such a list. On these lists take the auxiliary least fixed point $termpool=mu H$, where
$ H(X)(L) eqdef &forall sigma,L',sigma'. med pure((L,sigma) poolstep (L',sigma')) => \
    &quad S(sigma) wand fupd(top,emptyset) (fupd(emptyset,top) (S(sigma') sep X(L'))). $
This clause takes the step as a premise. It omits progress and postcondition checks. For example, a stuck pool satisfies this clause vacuously. Those checks were supplied by the first theorem.

The main part of the argument is the append law
$ termpool(L) sep termpool(R) tack.r termpool(L cat R). $
First, permutation preserves $termpool$ by induction. A scheduled position can be located in the other list, and the resulting lists are again permutations. Next use nested fixed-point induction, first on the left pool and then on the right. For a step in the left pool apply its induction hypothesis to the new left pool and the unchanged right pool. For a step in the right pool use its induction hypothesis with the unchanged left pool. In both cases frame the unscheduled resources across both updates. A permutation puts any newly spawned children at the end. Folding $H$ proves the law.

Induction on $twp$ at the full mask now gives $twp_top e post(Phi) tack.r termpool([(e,Phi)])$. A singleton value cannot step. For a non-value the residual and each child supply the induction hypotheses for singleton pools. Combine them by the append law. Finally induct on $termpool$ to obtain accessibility in the presence of $W_top sep S(sigma)$. Every step of the unannotated list lifts to an annotated step. Realize the two updates and apply the induction hypothesis to its successor. This is precisely the accessibility constructor. #qed

This result concerns all schedules, including unfair ones. A retry loop can be perfectly safe while failing the accessibility condition. @atomicity gives such a use of partial correctness.
