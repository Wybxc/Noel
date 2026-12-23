#import "layout.typ": *
#import "symbols.typ": *

#show: appendix
= Supporting proofs <supporting>
#let carries = math.class("relation", math.attach($<=$, br: $D$))
#let cat = math.class("binary", $plus.double$)
#let termpool = $cal(T)$
#let forkpost = $Phi_"f"$

== Transport along a resource embedding <transport>

The bank construction in @embeddings changes the resource algebra on which assertions are interpreted. We first give sufficient conditions for an update proved in a smaller algebra to remain valid in a larger one.

Let $j : X -> Y$ preserve the unit, composition and the core. Suppose $p : Y -> X$ preserves validity, $p(j(a))=a$, and for all $a,f$,
$ Valid_Y (j(a) dot f) <==> Valid_Y (f) and Valid_X (a dot p(f)). $
For the inclusion $a mapsto (a,eps)$ into a product this follows from componentwise validity. The condition is stable under composition. For two successive embeddings, apply the outer condition to the global frame, then the inner one to its projection. Validity of that projection follows from validity of the global frame. Finally, $p(j(eps))=eps$ and preservation of the unit by $j$ give $p(eps)=eps$. Taking $f=eps$ in the displayed condition shows that $j$ preserves and reflects validity.

The following definitions quantify over valid elements. Given $P$ on $X$ and $Q$ on $Y$, put
$ (j^* Q)(a) &eqdef Q(j(a)), \
  (j_! P)(r) &eqdef exists a. med j(a) incl r and P(a). $
Since $j$ preserves extension, restriction is upward closed. The existential in the second line explicitly allows an arbitrary additional resource. Notice that restriction evaluates $Q$ at the image of $a$. We need the projection $p$ only when reasoning about a frame.

#prop[Transport along a resource embedding][
  For assertions $P,P'$ on $X$ and $Q$ on $Y$, we have
  $ j_! P tack.r Q &quad "iff" quad P tack.r j^* Q, \
    j_! Own(a) &= Own(j(a)), \
    j_!(P sep P') &= j_! P sep j_! P', \
    j_!(upd P) &tack.r upd (j_! P). $
]

#proof If $j_! P tack.r Q$, test the entailment at $j(a)$ with witness $a$ to obtain $P tack.r j^* Q$. Conversely, from a witness $a$ for $j_! P$ at $r$ we obtain $Q(j(a))$, hence $Q(r)$ by upward closure.

For ownership, a witness $b$ with $a incl b$ and $j(b) incl r$ gives $j(a) incl r$. Conversely, if $j(a) incl r$ for valid $r$, then $j(a)$ is valid. Reflection of validity makes $a$ an admissible witness, even though the definition of $Own(a)$ did not assume its validity.

For separation, a witness $a$ for $j_!(P sep P')$ has factors $x,y$ with $x dot y incl a$ satisfying $P$ and $P'$. Their images give the required split in $Y$. In the other direction, choose the two small witnesses $x,y$ from a split of $r$ in $Y$. Then $j(x dot y)=j(x) dot j(y) incl r$, so the product $x dot y$ is valid by reflection and witnesses $j_!(P sep P')$.

Finally, take a witness $a$ for $j_!(upd P)$ at $r$ and a frame $f$ compatible with $r$. Since $j(a) incl r$, the frame condition gives both $Valid_Y (f)$ and $Valid_X (a dot p(f))$. Run the update at $a$ against $p(f)$, giving a witness $b$ for $P$ with $Valid_X (b dot p(f))$. Applying the frame condition in the opposite direction yields $Valid_Y (j(b) dot f)$. The image $j(b)$ satisfies $j_! P$ and is the required result. #qed

== Quantification and substitution through fixed points <indexed>

When a program proof is parameterized by an input, instantiating that input amounts to substitution in a family of assertions. For example, a postcondition in context $Gamma$ is an element of $A^(Gamma times Val)$. To specialize it at $g$ we precompose with $v mapsto (g,v)$. For a recursive specification we would like to specialize the solution of the equation and obtain the solution of the specialized equation. This works when substitution commutes with the defining operator.

We use the function-space model of _Fibered Separation Logic_ @fsl[§§3–4]. For $f : Delta -> Gamma$, substitution $f^* P=P ∘ f$ has both adjoints, the usual interpretation of quantification @fo. They take a join and a meet over each inverse image.
$ (exists_f X)(g) = ⋁_(f(d)=g) X(d), quad
  (forall_f X)(g) = ⋀_(f(d)=g) X(d). $
An empty inverse image gives bottom and top, respectively. For a projection we recover ordinary quantification over the omitted variable. The universal properties of the join and meet give
$ exists_f X <= Y quad "iff" quad X <= f^* Y, \
  f^* Y <= X quad "iff" quad Y <= forall_f X. $
For example, the function $i mapsto q_i$ in @closure sends a procedure entry to its query. The first adjunction lets us prove a bound on the resulting family by checking each entry separately.

#prop[Substitution through a fixed point][
  Suppose $F$ and $G$ are monotone on $A^Gamma$ and $A^Delta$ respectively, and $f^* F(X)=G(f^* X)$ for all $X$. Then
  $ f^* (nu F)=nu G, quad f^* (mu F)=mu G. $
]

#proof The commuting equation takes a fixed point of $F$ to one of $G$. This proves $f^* (nu F) <= nu G$ and $mu G <= f^* (mu F)$. For the converse in the greatest case put $Y=nu G$. From the unit $Y <= f^* exists_f Y$ we obtain
$ Y=G(Y) <= G(f^* exists_f Y) = f^* F(exists_f Y). $
Thus $exists_f Y <= F(exists_f Y)$ by adjunction. Coinduction gives $exists_f Y <= nu F$, which transposes to $Y <= f^* (nu F)$.

For the least case put $Y=mu G$. The counit $f^* forall_f Y <= Y$ gives
$ f^* F(forall_f Y)=G(f^* forall_f Y) <= G(Y)=Y. $
By adjunction $F(forall_f Y) <= forall_f Y$. Induction gives $mu F <= forall_f Y$, hence $f^* (mu F) <= Y$. #qed

The commuting equation must hold for the *entire* transformer. For instance, the child in @fig-step receives a new mask and postcondition. A change to the parameters of the parent has to respect this recursive occurrence as well. Monotonicity alone does not imply the commuting equation.

== Lifting a frame through the two fixed points <frames>

The proof of #rule-name[wp-post-frame] in @rules uses only that the one-step transformer preserves a certain relation. We make the relation explicit here and show how preservation extends to the greatest and least fixed points.

Let $D(i,j,R)$ relate two queries and a frame. Write $X carries Y$ when $X(i) sep R tack.r Y(j)$ for every triple in $D$. To express this condition as an ordinary pointwise inequality, we can collect all the ways of reaching $j$ or quantify over all the ways of leaving $i$.
$ I(X)(j) &eqdef exists i,R. med pure(D(i,j,R)) sep X(i) sep R, \
  U(Y)(i) &eqdef forall j,R. med pure(D(i,j,R)) => (R wand Y(j)). $
By the quantifier laws of @indexed and the adjunction between separating conjunction and the wand,
$ I(X) <= Y quad "iff" quad X carries Y quad "iff" quad X <= U(Y). $
For the left equivalence, unpack a witness $i,R$ and apply the hypothesis for that triple. For the right equivalence, move $R$ across entailment before quantifying over $j,R$.

#lemma[Preserving a frame][
  Let $F$ be monotone on the lattice of assertion families. If $X carries Y$ implies $F(X) carries F(Y)$ for every $X,Y$, then
  $ nu F carries nu F, quad mu F carries mu F. $
]
#proof Put $N=nu F$. Reflexivity of $I(N) <= I(N)$ gives $N carries I(N)$. Applying the hypothesis and unfolding $N$ gives $N carries F(I(N))$, or $I(N) <= F(I(N))$. Coinduction now yields $I(N) <= N$, which is the first conclusion.

Dually, for $M=mu F$ we have $U(M) carries M$. Applying the hypothesis gives $F(U(M)) carries M$, hence $F(U(M)) <= U(M)$. Induction yields $M <= U(M)$, which is the second conclusion. #qed

*The frame-preserving core.* Quantifying over all possible frames is a standard way to enforce locality @fr. For a predicate transformer $V$ at a fixed expression and mask, define
$ core(V)(Phi) eqdef forall R. med R wand V(lambda v. med Phi(v) sep R). $
This is the order-theoretic instance of the frame-preserving core @fsl[§6.1]. We show that it is the greatest transformer below $V$ satisfying the frame law.

Instantiating $R$ at $emp$ proves $core(V) <= V$. To establish the frame law, suppose we have $core(V)(Phi)$ and a frame $R$. For any additional frame $S$, instantiate the defining quantifier at $R sep S$. Associativity gives
$ core(V)(Phi) sep R sep S tack.r V(lambda v. med (Phi(v) sep R) sep S). $
Move $S$ across the entailment and quantify over it. This is the desired frame law for $core(V)$. Conversely, if $U <= V$ satisfies the frame law, then $U(Phi) sep R tack.r V(lambda v. med Phi(v) sep R)$ for every $R$. By adjunction $U <= core(V)$.

Both $wp$ and $twp$ satisfy the frame law by @rules, so the core leaves each unchanged. This argument concerns predicate transformers ordered by pointwise entailment. The more general universal property in @fsl[Cor. 6.12] concerns liftings of monads.

== Termination under arbitrary interleavings <termination>

A single total judgment gives an induction hypothesis for the main residual and for each new child. To combine them we use a least fixed point on whole pools, so that the next induction step can follow whichever thread the scheduler selects.

*The pool assertion.* Annotate each thread with its postcondition. A step preserves the annotation of the scheduled thread and appends the children with annotation $forkpost$. Write $L$ for an annotated list and use $poolstep$ for the lifted scheduling relation. Let $termpool=mu H$, where
$ H(X)(L) eqdef &forall sigma,L',sigma'. med pure((L,sigma) poolstep (L',sigma')) => \
    &quad S(sigma) wand fupd(top,emptyset) (fupd(emptyset,top) (S(sigma') sep X(L'))). $
The operator is monotone in $X$. It takes the step as a premise, so a pool with no transitions satisfies the clause vacuously, even if a thread is stuck. Safety and return values come from the separate safety argument in @adequacy.

Two elementary facts about this least fixed point will be useful. First, we may use strong induction,
$ H(X and termpool) <= X quad ==> quad termpool <= X. $
Indeed, monotonicity gives $H(X and termpool) <= H(termpool)=termpool$. With the premise, $X and termpool$ is pre-fixed, which suffices by ordinary induction.

Second, $termpool$ is invariant under permutation. Apply strong induction with the assertion that every permutation of the current list satisfies $termpool$. Each step of a permuted list selects an occurrence that we can locate in the original list, even when two threads have identical expressions. Stepping the corresponding occurrence leaves permuted residual lists with the same state change and children. Use the induction hypothesis at that permutation under the two updates and fold $H$. Applying this reasoning to the inverse permutation gives the other direction.

#lemma[Concatenation of terminating pools][
  $ termpool(L) sep termpool(R) tack.r termpool(L cat R). $
]
#proof Use strong induction on the left pool with the assertion
$ X(L) eqdef forall R. med termpool(R) wand termpool(L cat R). $
For this proof write $D(L)$ for the premise $H(X and termpool)(L)$ of the induction step. We have to combine $D(L)$ with $termpool(R)$. For that purpose use strong induction on the right pool with the assertion
$ Y(R) eqdef forall L. med D(L) wand termpool(L cat R). $
Thus our resources are $D(L)$ and $H(Y and termpool)(R)$. The latter entails $termpool(R)$ by monotonicity and folding. To prove $termpool(L cat R)$, unfold once and fix an arbitrary step of the combined pool.

If a thread in $L$ steps, apply $D(L)$ to its transition in the left pool, framing $termpool(R)$ across both updates. The new left pool $L'$ satisfies $X(L')$, so its wand combines with the unchanged right pool to yield $termpool(L' cat R)$. The children in $L'$ occur before $R$, whereas the combined scheduling rule appends them after $R$. Permutation invariance puts them in the required positions.

If a thread in $R$ steps, use $H(Y and termpool)(R)$ for its transition and frame $D(L)$ across both updates. The new right pool $R'$ satisfies $Y(R')$, whose wand accepts exactly $D(L)$ and yields $termpool(L cat R')$. In both cases the scheduled transition also restores the state interpretation. This establishes the inner induction step. Its conclusion gives $D(L) tack.r X(L)$ by transposing the wand, completing the outer induction. #qed

*From a thread to a pool.* Induct on $twp$ to establish
$ twp_top e post(Phi) tack.r termpool([(e,Phi)]). $
The induction predicate requires the singleton assertion at the full mask and is trivially true at every other mask. A singleton value has no step. For a non-value, each step of the singleton arises from a step of $e$. Apply the universal clause of @fig-step to that transition. The residual and all children have full mask, so the induction hypotheses give their singleton pool assertions. Repeated concatenation, starting with the empty pool, gives the assertion for the entire successor. The two updates and the restored state are exactly those required by $H$.

*From a pool to accessibility.* To remove the annotations, let $upright("map")(pi_1,L)$ project each expression out of its pair and write $upright("Acc")(T,sigma)$ for accessibility of the configuration $(T,sigma)$ under pool steps. We induct on $termpool$ with the following assertion at $L$.
$ forall sigma. med (W_top sep S(sigma)) wand pure(upright("Acc")(upright("map")(pi_1,L),sigma)) $
The wand lets us supply the shared resources for the state in which the next step occurs. Without this quantification the induction hypothesis would refer to the old state even after a thread had changed it.

Fix $sigma$ and supply $W_top sep S(sigma)$. To establish accessibility, consider an arbitrary step of the unannotated pool. It lifts to a step from $L$ to some $L'$ by retaining the existing postconditions and assigning $forkpost$ to new children. In the induction step for $H$, the transition and $S(sigma)$ give us two successive updates. Composing them and supplying $W_top$ gives a basic update as in @adequacy. Realizing it yields a valid resource satisfying $W_top sep S(sigma')$ together with the induction assertion for $L'$. Its wand at $sigma'$ establishes accessibility of the unannotated successor. Every immediate successor is therefore accessible, as required.
