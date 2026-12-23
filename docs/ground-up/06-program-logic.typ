#import "layout.typ": *
#import "symbols.typ": *

= Weakest preconditions for concurrent programs <program>

#let forkpost = $Phi_"f"$
#let fs = $arrow(e)_"f"$
#let cat = math.class("binary", $plus.double$)
#let termpool = $cal(T)$

A loop $ell$ steps back to itself. A load from an unallocated cell gets stuck. Neither returns a value, yet only the first is safe. A proof of termination must rule out both.

== Two fixed points on a deterministic machine <pure-programs>

On a deterministic machine with one state, no forks and no ghost updates, an expression either is a value, has a unique successor, or is stuck. For a postcondition $Phi$, the precondition $J(e,Phi)$ should satisfy the corresponding equation
$ J(v,Phi)=Phi(v), quad J(e,Phi)=J(e',Phi), quad J(e_"stuck",Phi)=fls. $
These equations determine $J$ uniquely along every finite run.

At the loop the equation reduces to $J(ell,Phi)=J(ell,Phi)$. Any assertion solves it. The greatest fixed point picks $tru$, allowing safe divergence. The least picks $fls$, as in Dijkstra's terminating weakest precondition @fixed.

With nondeterminism, checking a single successor would miss a branch that gets stuck. Checking all successors would accept a stuck instruction vacuously. For a non-value we need both a transition and a proof covering every transition.

Matsushita uses this pair of fixed points for partial and total correctness in a non-step-indexed separation logic @matsushita[ch. 1, Eq. (1.10)]. In a concurrent language we must also account for interference between steps.

== What survives interference <state>

Fix types $Expr$, $Val$, and $State$. Values embed into expressions, admit a partial inverse defined exactly on the image, and take no steps. Write $red(e,sigma)$ when $e$ can step in state $sigma$.

A thread about to load from a cell may own just that cell. The scheduler never supplies assertions when it picks a thread to run. In the proof, a *state interpretation* $S(sigma)$ connects the resources of all the threads to the current physical state $sigma$.

The proof accepts $S(sigma)$ under a wand for every $sigma$ and returns $S(sigma')$ after the step. While other threads run, the local permission stays in the frame. In the heap model of @heap, the next time our thread runs it can combine this permission with the heap authority in the new state interpretation. Whatever else has changed, the cell must still hold the promised value.

== Forking threads and dividing obligations <fork>

A thread step $(e,sigma) step (e',sigma',fs)$ yields a residual expression $e'$, a new state $sigma'$, and a finite child list $fs$, empty for ordinary steps. A pool advances one thread in place and appends children.

#align(center, infer(
  $(e,sigma) step (e',sigma',fs)$,
  $(T_1 cat [e] cat T_2,sigma) poolstep (T_1 cat [e'] cat T_2 cat fs,sigma').$,
))

The head remains the main thread even after it returns. Together, $S$ and a postcondition $forkpost$ for all children form a *world*. Given a candidate precondition $X(msk,e,Phi)$, spawning $fs$ requires
$ bigast_(a in fs) X(top,a,forkpost) = bigast_(i=1)^n X(top,e_i,forkpost)
  quad "for" quad fs=[e_1,dots,e_n]. $
This product counts occurrences. Even identical children need separate proofs at mask $top$, so a parent cannot give both of them exclusive ownership of one cell. The parent receives no result from a fork and may return early. A stuck child still breaks safety, and a diverging child still breaks termination.

== A common transformer for partial and total correctness <transformer>

We work in a complete BI $A$ with same-mask introduction and the update laws in @fig-masks. The state, mask and fork clauses follow Iris @iris[Fig. 14 and §7.3]. Only adequacy will need a concrete implementation of these updates.

A *query* $(msk,e,Phi)$ fixes the mask, expression and postcondition. Families $X$ of assertions indexed by queries are ordered pointwise as in @assertions. Given $X$ for the residual programs, the *one-step condition* $F(X)$ specifies what the proof must establish now.

A value owes its postcondition up to a same-mask update. For a non-value the proof accepts $S(sigma)$ and lowers the mask to $emptyset$. This accounts for any invariants it opens and reserves the unused permissions for restoration. It must establish reducibility and cover every possible step. Restoring $msk$ after the step returns $S(sigma')$, the residual judgment and a judgment for each child.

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
  $ twp_msk e post(Phi) tack.r wp_msk e post(Phi) $
]

In @fig-step the antecedents of the wand and implication are independent of $X$. All occurrences of $X$ are positive, including those in the product over children. Thus $F$ is monotone. Its least fixed point lies below its greatest. Every descendant inherits the parent's choice of fixed point. A parent that returns after forking a divergent child may satisfy $wp$ even though it fails $twp$.

Setting $S=emp$ and taking updates to be the identity recovers @pure-programs on a deterministic machine without forks.

== Rules for closed programs <rules>

Every rule in @fig-wp-rules holds for both fixed points. We use the same judgment throughout a rule. @ordinary gives the derivations.

The proof of #rule-name[wp-post-frame] explains how one argument can serve both induction and coinduction. Take two families $X,Y$ such that, for every $msk,e,Phi,Psi$ and frame $R$,
$ (forall v. med Phi(v) sep R tack.r Psi(v)) quad ==> quad X(msk,e,Phi) sep R tack.r Y(msk,e,Psi). $
The same relation holds between $F(X)$ and $F(Y)$. At a value, frame $R$ through the update and apply the premise on postconditions. At a non-value, carry $R$ through both updates and use it for the main residual alone. For each child apply the relation with $emp$. In particular, even if $R$ is exclusive, spawning more threads costs no further copies.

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

The order argument in @frames lifts this property to each extremal fixed point and relates it to the frame-preserving core of a predicate transformer @fsl[§6.1]. The frame may depend on parameters fixed before the call.

Let $K$ be an evaluation context mapping non-values to non-values, lifting hole steps while preserving state changes and children, and reflecting each step of $K[e]$ back to a step of $e$ while $e$ is a non-value. Closed #rule-name[wp-bind] follows by coinduction for $wp$ on an enlarged family and induction for $twp$ on a strengthened one. When the hole contains a value, unfolding the premise yields a same-mask update that composes into the continuation. For a non-value, lifting establishes reducibility and reflection reduces each step of $K[e]$ to a step of $e$. Only the main residual inherits the continuation.

Both proofs unfold the premise about the hole. An open proof can use closed theorems freely, but it cannot unfold a pending contract. This is the difficulty with sequencing in @soundness.

*Primitive operations.* Let $e$ be a non-value. Assume $S(sigma) sep R$ entails a pure guard $G(sigma)$ that guarantees reducibility. If every step from such a state returns a value $v$ without spawning children and satisfies
$ S(sigma) sep R tack.r fupd(msk) (S(sigma') sep Phi(v)), $
then $R tack.r twp_msk e post(Phi)$. The proof reserves the permissions to restore the mask, uses the guard for reducibility and applies the update for each possible outcome. Weakening gives the partial specification.

== Adequacy for thread pools <adequacy>

An abstract update law gives us no witness of a valid resource. For adequacy we work in $A=asrt(M)$ and require the concrete interpretation
$ fupd(msk,msf) P = W_msk wand upd (W_msf sep P). $
Here $W_msk$ accounts for the invariant registry and the current mask (@satisfaction). Supplying it exposes a basic update, which by @fig-bi produces a valid resource while preserving any compatible frame.

Both results start with the same initialization premise for the main thread $e$, initial state $sigma$, judgment $J$, and result predicate $phi$,
$ exists r. med Valid(r) and r ⊨ (W_top sep S(sigma) sep J_top thin e post(v. med pure(phi(v)))). $
#theorem[Safety of the pool][
  Under the initialization premise for $J=wp$, every thread in every configuration reachable from $([e],sigma)$ in finitely many pool steps is either a value or reducible in the current state. Whenever the head is a value $v$, we have $phi(v)$.
]
#proof Maintain a valid resource for $W_top$, one state interpretation and a separating product of thread judgments, using $forkpost$ for every thread except the head. For any non-value thread we can supply $S(sigma)$ to its wand and frame all other threads through the two updates. The first establishes reducibility. The second restores $W_top$ and the state interpretation and supplies judgments for the selected thread's residual and its children. Induction on reachability preserves the invariant, and unfolding at a head value yields $phi(v)$. #qed

For termination we must account even for threads that have yet to be spawned. Define *accessibility* inductively. A configuration is accessible if all its immediate successors are accessible.

#theorem[Strong termination][
  Under the initialization premise for $J=twp$, the safety and result conclusions above hold, and $([e],sigma)$ is accessible under pool steps.
]
#proof Safety follows from $mu F <= nu F$. For termination we use a least fixed point $termpool$ on lists of threads annotated with postconditions. It requires us to restore the shared state after every pool step. Its key property is
$ termpool(L) sep termpool(R) tack.r termpool(L cat R). $
A step in $R$ leaves $L$ unchanged. An induction on $L$ alone would give no hypothesis to apply. We nest a strong induction on $R$ inside one on $L$, keeping the unfolded premise for $L$ across every step of $R$. Induction on $twp$ then gives $twp_top e post(Phi) tack.r termpool([(e,Phi)])$, using the append property to combine the main residual with its children. Finally, induction on $termpool$ in the presence of $W_top sep S(sigma)$ gives accessibility. @termination spells out these three arguments. #qed

Strong termination rules out infinite runs even under an unfair scheduler. Safety alone still applies to a loop that may retry forever.
