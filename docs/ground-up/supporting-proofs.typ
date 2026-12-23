#import "layout.typ": *
#import "symbols.typ": *

#show: appendix
= Supporting proofs <supporting>
#let carries = math.class("relation", math.attach($<=$, br: $D$))
#let cat = math.class("binary", $plus.double$)
#let termpool = $cal(T)$
#let forkpost = $Phi_"f"$

== Transport along a resource embedding <transport>

Suppose a library has proved a frame-preserving update in a resource algebra $X$. The bank construction in @embeddings places $X$ inside a larger algebra $Y$. To use the update there, we must preserve compatibility with every frame in $Y$, even though our proof speaks only about frames in $X$. A projection lets us bring such a frame back to $X$.

Suppose $j : X -> Y$ preserves the unit, composition, and the core. Suppose also that $p : Y -> X$ preserves validity and that $p(j(a))=a$ for all $a$. We require the following condition for every $a$ and $f$.
$ Valid_Y (j(a) dot f) <==> Valid_Y (f) and Valid_X (a dot p(f)). $
For the product inclusion $a mapsto (a,eps)$, this equivalence follows directly from componentwise validity. The condition is also stable under composition. Given two successive embeddings, apply the outer equivalence to the global frame and then apply the inner equivalence to its projection. That second step is justified because the outer projection preserves validity, turning a valid global frame into a valid intermediate one. Finally, $p(j(eps))=eps$ together with $j$ preserving the unit gives $p(eps)=eps$. Setting $f=eps$ in the displayed equivalence then shows that $j$ both preserves and reflects validity.

With $j$ in hand, we can pull assertions back from $Y$ to $X$ and push them forward from $X$ to $Y$. Quantifying over valid elements, we define for $P$ on $X$ and $Q$ on $Y$
$ (j^* Q)(a) &eqdef Q(j(a)), \
  (j_! P)(r) &eqdef exists a. med j(a) incl r and P(a). $
Restriction evaluates $Q$ at the image $j(a)$, and remains upward closed because $j$ preserves extension. Pushforward $j_! P$ builds upward closure into its existential by allowing any valid $r$ extending $j(a)$. Notice that $p$ never appears in either definition. The projection enters only when we reason about a frame during an update.

#prop[Transport along a resource embedding][
  For assertions $P,P'$ on $X$ and $Q$ on $Y$, we have
  $ j_! P tack.r Q &quad "iff" quad P tack.r j^* Q, \
    j_! Own(a) &= Own(j(a)), \
    j_!(P sep P') &= j_! P sep j_! P', \
    j_!(upd P) &tack.r upd (j_! P). $
]

#proof Suppose first that $j_! P tack.r Q$. Given $a$ with $P(a)$, $a$ itself witnesses $j_! P$ at $j(a)$, so testing the entailment at $j(a)$ yields $Q(j(a))$. Thus $P tack.r j^* Q$. Conversely, suppose $P tack.r j^* Q$ and let $a$ witness $j_! P$ at $r$, so $j(a) incl r$ and $P(a)$. The hypothesis gives $Q(j(a))$, and upward closure of $Q$ yields $Q(r)$.

For ownership, a witness $b$ for $j_! Own(a)$ at $r$ satisfies $a incl b$ and $j(b) incl r$, which yields $j(a) incl r$ because $j$ preserves extension. In the reverse direction, assume $j(a) incl r$ for a valid $r$. Downward closure of validity makes $j(a)$ valid, and reflection of validity makes $a$ valid in $X$. That makes $a$ an admissible witness for the existential, even though the definition of $Own(a)$ did not assume that $a$ was valid.

For separating conjunction, let $a$ witness $j_!(P sep P')$ at $r$. Choose $x,y$ with $x dot y incl a$ satisfying $P$ and $P'$ respectively. Because $j$ preserves composition and extension, $j(x) dot j(y)=j(x dot y) incl j(a) incl r$, splitting $r$ in $Y$ into pieces that satisfy $j_! P$ and $j_! P'$. Conversely, suppose $r$ splits in $Y$ into two parts satisfying $j_! P$ and $j_! P'$. Choose witnesses $x$ for $P$ and $y$ for $P'$ in $X$ whose images $j(x)$ and $j(y)$ lie below those two parts. Then $j(x dot y)=j(x) dot j(y) incl r$. Since $r$ is valid, $j(x dot y)$ is valid in $Y$, so reflection of validity makes $x dot y$ valid in $X$. That product witnesses $j_!(P sep P')$ at $r$.

Finally, let $a$ witness $j_!(upd P)$ at $r$, and let $f$ be any frame compatible with $r$ in $Y$. Since $j(a) incl r$, we have $Valid_Y (j(a) dot f)$. The frame condition extracts both $Valid_Y (f)$ and $Valid_X (a dot p(f))$. Running the update in $X$ at $a$ against the projected frame $p(f)$ produces a witness $b$ for $P$ with $Valid_X (b dot p(f))$. Applying the frame condition in the opposite direction combines $Valid_Y (f)$ and $Valid_X (b dot p(f))$ into $Valid_Y (j(b) dot f)$. The image $j(b)$ satisfies $j_! P$ and supplies the required result. #qed

== Pushing substitution through fixed points <indexed>

Program proofs are usually parameterized by inputs, and instantiating an input amounts to substituting into a family of assertions. A postcondition in context $Gamma$, for instance, is an element of $A^(Gamma times Val)$, and specializing it at $g$ precomposes with $v mapsto (g,v)$. When a specification is defined recursively as a fixed point, we want specializing the solution to produce the same assertion as solving the specialized equation. That interchange works whenever substitution commutes with the defining operator, and the two adjoints of substitution give us a short proof.

We work in the function-space model of _Fibered Separation Logic_ @fsl[§§3–4]. For any function $f : Delta -> Gamma$, substitution $f^* P=P ∘ f$ admits both a left and a right adjoint, matching the standard interpretation of quantification @fo. They take a join and a meet over each inverse image of $f$.
$ (exists_f X)(g) = ⋁_(f(d)=g) X(d), quad
  (forall_f X)(g) = ⋀_(f(d)=g) X(d). $
An empty inverse image yields bottom for $exists_f$ and top for $forall_f$. When $f$ is a projection, these operations recover ordinary existential and universal quantification over the omitted variable. The universal properties of joins and meets give the two adjunctions.
$ exists_f X <= Y quad "iff" quad X <= f^* Y, \
  f^* Y <= X quad "iff" quad Y <= forall_f X. $
In @closure, for example, the map $i mapsto q_i$ sends each procedure entry to its query. The first adjunction lets us establish a bound on the resulting family by checking each entry separately.

#prop[Substitution through a fixed point][
  Suppose $F$ and $G$ are monotone on $A^Gamma$ and $A^Delta$ respectively, and $f^* F(X)=G(f^* X)$ for all $X$. Then
  $ f^* (nu F)=nu G, quad f^* (mu F)=mu G. $
]

#proof By the commuting equation, $f^*$ maps any fixed point of $F$ to a fixed point of $G$. That immediately gives one inequality for each fixed point, namely $f^* (nu F) <= nu G$ and $mu G <= f^* (mu F)$.

The reverse inequalities rely on the two adjoints. For the greatest fixed point, put $Y=nu G$. From the unit $Y <= f^* exists_f Y$ of the left adjunction, monotonicity of $G$ and the commuting equation give
$ Y=G(Y) <= G(f^* exists_f Y) = f^* F(exists_f Y). $
Transposing across the left adjunction turns this into $exists_f Y <= F(exists_f Y)$. Coinduction then gives $exists_f Y <= nu F$, which transposes back to $Y <= f^* (nu F)$.

For the least fixed point, put $Y=mu G$ and dualize with the right adjoint. From the counit $f^* forall_f Y <= Y$, monotonicity of $G$ and the commuting equation give
$ f^* F(forall_f Y)=G(f^* forall_f Y) <= G(Y)=Y. $
Transposing across the right adjunction gives $F(forall_f Y) <= forall_f Y$. Induction yields $mu F <= forall_f Y$, and transposing back gives $f^* (mu F) <= Y$. #qed

The scope of the commuting premise matters. The equation $f^* F(X)=G(f^* X)$ must hold for the *entire* transformer, including every recursive occurrence inside it. In @fig-step, for instance, a forked child receives a new mask and postcondition, so any change to the parent's parameters must respect that recursive call as well. Monotonicity of $F$ and $G$ alone does not imply the commuting equation.

== Lifting a frame through both fixed points <frames>

The proof of #rule-name[wp-post-frame] in @rules reduces both fixed points to a single check on the one-step transformer. An adjunction between two ways of moving the frame across an entailment explains why this works.

Let $D(i,j,R)$ relate two queries $i$ and $j$ with a frame $R$. Write $X carries Y$ when $X(i) sep R tack.r Y(j)$ holds for every triple $(i,j,R)$ in $D$. Induction and coinduction act on pointwise inequalities rather than binary relations, so we repackage $X carries Y$ in two dual forms. The operator $I(X)$ collects all ways of reaching $j$ from some $i$ with a frame $R$, while $U(Y)$ quantifies over all ways of leaving $i$ to reach some $j$ with a frame $R$.
$ I(X)(j) &eqdef exists i,R. med pure(D(i,j,R)) sep X(i) sep R, \
  U(Y)(i) &eqdef forall j,R. med pure(D(i,j,R)) => (R wand Y(j)). $
By the quantifier laws of @indexed and the adjunction between separating conjunction and the wand, both operators express the same relation.
$ I(X) <= Y quad "iff" quad X carries Y quad "iff" quad X <= U(Y). $
For the left equivalence, unpacking a witness $(i,R)$ satisfying $D(i,j,R)$ reduces $I(X) <= Y$ to checking $X(i) sep R tack.r Y(j)$ for that triple. For the right equivalence, we separate the carried resource $X(i)$ from the frame $R$ by moving $R$ across the entailment into the wand $R wand Y(j)$ before quantifying over $j$ and $R$.

#lemma[Preserving a frame][
  Let $F$ be monotone on the lattice of assertion families. If $X carries Y$ implies $F(X) carries F(Y)$ for every $X,Y$, then
  $ nu F carries nu F, quad mu F carries mu F. $
]

#proof Put $N=nu F$. Reflexivity of $I(N) <= I(N)$ translates across the left equivalence to $N carries I(N)$. Applying the one-step preservation hypothesis gives $F(N) carries F(I(N))$, and unfolding $N=F(N)$ turns this into $N carries F(I(N))$, or equivalently $I(N) <= F(I(N))$. Coinduction now yields $I(N) <= N$, which is $N carries N$.

For the least fixed point, put $M=mu F$ and use the right equivalence instead. Reflexivity of $U(M) <= U(M)$ translates to $U(M) carries M$. One-step preservation gives $F(U(M)) carries F(M)$, which by folding $F(M)=M$ reads $F(U(M)) carries M$, or equivalently $F(U(M)) <= U(M)$. Induction yields $M <= U(M)$, which is $M carries M$. #qed

*The frame-preserving core.* Quantifying over all possible frames is a standard way to enforce locality @fr. For a predicate transformer $V$ at a fixed expression and mask, define
$ core(V)(Phi) eqdef forall R. med R wand V(lambda v. med Phi(v) sep R). $
This is the order-theoretic instance of the frame-preserving core @fsl[§6.1], and it is the greatest transformer below $V$ that satisfies the frame law.

All three properties follow directly from the definition. Instantiating $R$ at $emp$ shows $core(V) <= V$.

To prove the frame law, suppose we hold $core(V)(Phi)$ together with a frame $R$. To establish $core(V)(lambda v. med Phi(v) sep R)$, fix any additional frame $S$ requested by the outer wand and instantiate the defining quantifier of $core(V)(Phi)$ at the combined frame $R sep S$. Associativity of separating conjunction gives
$ core(V)(Phi) sep R sep S tack.r V(lambda v. med (Phi(v) sep R) sep S). $
Moving the extra frame $S$ across the entailment into the wand while keeping $core(V)(Phi) sep R$ on the left, then quantifying over $S$, gives the frame law for $core(V)$.

Finally, if a transformer $U <= V$ satisfies the frame law, then $U(Phi) sep R tack.r V(lambda v. med Phi(v) sep R)$ holds for every frame $R$. Transposing $R$ into the wand and quantifying over $R$ yields $U <= core(V)$.

Both $wp$ and $twp$ satisfy the frame law by @rules, so taking the core leaves each unchanged. This argument concerns predicate transformers ordered by pointwise entailment. The more general universal property in @fsl[Cor. 6.12] concerns liftings of monads.

== Termination under arbitrary interleavings <termination>

Induction on a total judgment gives us a hypothesis for the residual thread and one for each child. To use them together under arbitrary interleavings, we lift termination to a least fixed point on whole thread pools.

*The pool assertion.* Annotate each thread with its postcondition. A step preserves the annotation of the scheduled thread and appends any forked children with annotation $forkpost$. Write $L$ for an annotated list and $poolstep$ for the lifted scheduling relation. Let $termpool=mu H$, where
$ H(X)(L) eqdef &forall sigma,L',sigma'. med pure((L,sigma) poolstep (L',sigma')) => \
    &quad S(sigma) wand fupd(top,emptyset) (fupd(emptyset,top) (S(sigma') sep X(L'))). $
The operator $H$ is monotone in $X$. Because it takes the step as a premise, a pool with no outgoing transitions satisfies $H(X)$ vacuously, even if a thread is stuck. Safety and return values are not enforced here, as they come from the separate safety argument in @adequacy.

Two elementary facts about $termpool$ do the main work below. First, we have strong induction.
$ H(X and termpool) <= X quad ==> quad termpool <= X. $
Monotonicity of $H$ gives $H(X and termpool) <= H(termpool)=termpool$. Combining that with the premise $H(X and termpool) <= X$ makes $X and termpool$ pre-fixed for $H$, so ordinary induction yields $termpool <= X$.

Second, $termpool$ is invariant under permutation. Apply strong induction to the assertion that every permutation of the current list satisfies $termpool$. Each step of a permuted list selects a specific thread occurrence, which we can locate in the original list even when two threads have identical expressions. Stepping that corresponding occurrence produces the same state change and the same children, leaving successor lists that are again permutations of each other. Under the two updates, the induction hypothesis applies to that permutation of the successor, and folding $H$ closes the step. Applying the same reasoning to the inverse permutation yields the reverse direction.

#lemma[Concatenation of terminating pools][
  $ termpool(L) sep termpool(R) tack.r termpool(L cat R). $
]

#proof Because either pool may take the next step, we run a nested strong induction. First, induct strongly on the left pool $L$ with the assertion
$ X(L) eqdef forall R. med termpool(R) wand termpool(L cat R). $
Write $D(L)$ for the premise $H(X and termpool)(L)$ of this outer induction step. Alongside the usual unfolding $H(termpool)(L)$ we now have an induction hypothesis $X$ for every successor of $L$. Proving $X(L)$ means combining $D(L)$ with a folded right pool $termpool(R)$ to obtain $termpool(L cat R)$.

If the next step is on the right, we will still have $D(L)$ available. This suggests the following assertion for an inner strong induction on $R$.
$ Y(R) eqdef forall L. med D(L) wand termpool(L cat R). $
The two induction hypotheses expect different inputs. The outer hypothesis $X(L')$ takes the folded assertion $termpool(R)$. The inner hypothesis $Y(R')$ takes the left premise $D(L)$, including its induction hypothesis.

In the inner induction step, we hold $D(L)$ for the left pool and $H(Y and termpool)(R)$ for the right pool. Monotonicity of $H$ and folding $H(termpool)=termpool$ weaken $H(Y and termpool)(R)$ to $termpool(R)$ whenever we need the folded right pool. To establish $termpool(L cat R)$, unfold $termpool$ once and fix an arbitrary step of the combined pool $L cat R$ together with the state interpretation $S(sigma)$.

If a thread in $L$ steps, apply $D(L)$ to its transition in the left pool, framing the folded resource $termpool(R)$ across both updates. The updates restore $S(sigma')$ and deliver $(X and termpool)(L')$ for the new left pool $L'$. Extracting $X(L')$ and feeding the framed resource $termpool(R)$ to its wand yields $termpool(L' cat R)$. Any children spawned by the step sit at the end of $L'$, before $R$, whereas the combined scheduling rule appends them after $R$. Permutation invariance moves those children into the required positions.

If instead a thread in $R$ steps, apply $H(Y and termpool)(R)$ to its transition in the right pool, framing $D(L)$ across both updates. The updates restore $S(sigma')$ and deliver $(Y and termpool)(R')$ for the new right pool $R'$. Extracting $Y(R')$ and feeding the framed resource $D(L)$ to its wand yields $termpool(L cat R')$. Here any children spawned by $R$ already sit at the end of $R'$, so no permutation is needed.

In both cases the scheduled transition restores $S(sigma')$ and lands in $termpool$ for the combined successor. This completes the inner induction, giving $termpool(R) tack.r Y(R)$. Transposing the wand yields $D(L) tack.r X(L)$, completing the outer induction. #qed

*From a thread to a pool.* We connect per-thread total judgments to singleton pools by inducting on $twp$ to establish
$ twp_top e post(Phi) tack.r termpool([(e,Phi)]). $
The induction predicate demands the singleton assertion $termpool([(e,Phi)])$ at the full mask $top$ and holds trivially at every other mask. A singleton value has no step, so the assertion holds vacuously. For a non-value, every step of the singleton pool comes from a step of $e$. Applying the universal clause of @fig-step to that transition gives induction hypotheses for the residual expression and for every forked child, all at the full mask $top$, which supply their singleton pool assertions. Starting from the empty pool, which satisfies $termpool$ vacuously, repeated concatenation builds $termpool$ for the entire successor pool. The two updates and the restored state interpretation match $H$ exactly.

*From a pool to accessibility.* To erase the annotations, let $upright("map")(pi_1,L)$ project each expression out of its pair and write $upright("Acc")(T,sigma)$ for accessibility of the configuration $(T,sigma)$ under unannotated pool steps. We induct on $termpool$ with the following assertion at $L$.
$ forall sigma. med (W_top sep S(sigma)) wand pure(upright("Acc")(upright("map")(pi_1,L),sigma)) $
Quantifying over $sigma$ lets us use the induction hypothesis in the state reached by a step, even when earlier threads have changed that state.

For the induction step, fix a state $sigma$ and supply $W_top sep S(sigma)$ to the wand. To establish accessibility of $(upright("map")(pi_1,L),sigma)$, consider an arbitrary step of the unannotated pool. Lift that transition to an annotated step from $(L,sigma)$ to $(L',sigma')$ by retaining the existing postconditions and assigning $forkpost$ to newly forked children.

Applying the $H$ premise to this lifted step and $S(sigma)$ yields two successive updates. Composing them and supplying $W_top$ produces a basic update, as in @adequacy. Realizing that update yields a valid resource satisfying $W_top sep S(sigma')$ alongside the induction hypothesis for $L'$. Instantiate this hypothesis at $sigma'$ and supply $W_top sep S(sigma')$ to its wand. We obtain accessibility of the unannotated successor $(upright("map")(pi_1,L'),sigma')$. Since every immediate successor is accessible, $(upright("map")(pi_1,L),sigma)$ is accessible as required.
