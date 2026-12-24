#import "layout.typ": *
#import "symbols.typ": *

#show: appendix
= Supporting proofs <supporting>
#let carries = math.class("relation", math.attach($<=$, br: $D$))
#let cat = math.class("binary", $plus.double$)
#let termpool = $cal(T)$
#let forkpost = $Phi_"f"$

== Strict separation of supported and exact representations <separation>

The lock example in @storage shows how to install an invariant without knowing whether its body has an exact formula. For all we have seen so far, a sufficiently ingenious choice of formula might always suffice. We now use the invariant registry itself to construct an assertion for which no such choice is possible.

#prop[A strict separation][
  In the model of @base there is a persistent assertion $P$ such that no formula denotes $P$ exactly, yet for every $msk$ and $ns$,
  $ emp tack.r fupd(msk) inv(P,ns). $
]
#proof
We use the fact that a registry records the syntax of its rows. For each formula $c$ form the tree $m(c) = pure(tru) or c$. All these trees denote truth, so any one of them can be installed at no cost. The tree still contains $c$, and two such trees are equal only if their right subtrees are equal.

Fix one name $iota_0$ and let $r_c$ consist of just the handle for the row $(iota_0,m(c))$. Each $r_c$ is valid and is its own core. We use these resources to test the proposed formulas one at a time. Define $P$ to assert that the caller has a handle for some $m(c)$, at any name, for which the test of $c$ fails.
$ r ⊨ P quad "iff" quad exists c,iota. med r ⊨ handle(iota,m(c)) and r_c ⊭ den(c). $
This is an upward-closed predicate. The test on $r_c$ is independent of $r$, and all the evidence needed from $r$ survives in its core. Thus $P$ is persistent.

The only handle in $r_d$ bears the formula $m(d)$, so testing $P$ at this resource forces the witness $c$ to be $d$. Conversely, if $d$ fails its test we may use that very handle. Consequently
$ r_d ⊨ P quad "iff" quad r_d ⊭ den(d). $
No $d$ can denote $P$.

Finally, take $c$ to be the formula for false. Its test certainly fails. Install the trivially true $m(c)$ at a fresh name by @access. The resulting handle establishes $P$, independently of which fresh name we obtained. Since $P$ is persistent, this gives us the support to represent $P$ by the formula for truth and the initial assertion to install it as an invariant. Composing the two updates proves the claim.
#qed

The label $m(c)$ makes the test for each formula observable on a valid resource. The argument leaves open which particular procedure contracts have exact formulas. The lock proof in @storage works independently of the answer.

== Transport along resource embeddings <transport>

The embeddings of @embeddings let a library prove its resource laws before it knows which other libraries will share the model. A local update in $X$ accounts for every compatible frame in $X$. After embedding $X$ into $Y$ we have to account for arbitrary global frames. Projecting such a frame back into $X$ recovers the part to which the library's proof applies. We show how to carry out the update while preserving the entire frame.

Let $j : X -> Y$ preserve the unit, composition, and the algebraic core. Let $p : Y -> X$ preserve validity and satisfy $p(j(a))=a$ for all $a$. We require that every $a$ in $X$ and every $f$ in $Y$ satisfy the frame condition
$ Valid_Y (j(a) dot f) <==> Valid_Y (f) and Valid_X (a dot p(f)). $
For the product inclusion $a mapsto (a,eps)$, this equivalence follows directly from componentwise validity. The condition is also stable under composition. Given two successive embeddings, apply the outer equivalence to the global frame and then apply the inner equivalence to its projection. That second step is justified because the outer projection preserves validity, turning a valid global frame into a valid intermediate one. Finally, combining $p(j(eps))=eps$ with $j(eps)=eps$ gives $p(eps)=eps$. Setting $f=eps$ in the displayed equivalence then shows that $j$ both preserves and reflects validity.

With $j$ in hand, we pull assertions back from $Y$ to $X$ and push them forward from $X$ to $Y$. Quantifying over valid elements, we define for $P$ on $X$ and $Q$ on $Y$
$ (j^* Q)(a) &eqdef Q(j(a)), \
  (j_! P)(r) &eqdef exists a. med j(a) incl r and P(a). $
Restriction preserves upward closure because $j$ preserves extension. The existential in the pushforward builds in upward closure by allowing $r$ to extend $j(a)$. Neither definition mentions the projection $p$.

#prop[Transport along a resource embedding][
  For assertions $P,P'$ on $X$ and $Q$ on $Y$, we have
  $ j_! P tack.r Q &quad "iff" quad P tack.r j^* Q, \
    j_! Own(a) &= Own(j(a)), \
    j_!(P sep P') &= j_! P sep j_! P', \
    j_!(upd P) &tack.r upd (j_! P). $
]

#proof Once we have preservation and reflection of validity, only the update law uses $p$ to transport a frame.

For the adjunction, suppose first that $j_! P tack.r Q$. Given a valid $a$ with $P(a)$, $a$ itself witnesses $j_! P$ at $j(a)$, so testing the entailment at $j(a)$ yields $Q(j(a))$. Thus $P tack.r j^* Q$. Conversely, suppose $P tack.r j^* Q$ and let $a$ witness $j_! P$ at $r$, so $j(a) incl r$ and $P(a)$. The hypothesis gives $Q(j(a))$, and upward closure of $Q$ yields $Q(r)$.

For ownership, a witness $b$ for $j_! Own(a)$ at $r$ satisfies $a incl b$ and $j(b) incl r$, which yields $j(a) incl r$ because $j$ preserves extension. In the reverse direction, assume $j(a) incl r$ for a valid $r$. Downward closure of validity makes $j(a)$ valid, and reflection of validity makes $a$ valid in $X$. Thus $a$ is itself an admissible witness.

For separating conjunction, let $a$ witness $j_!(P sep P')$ at $r$. Choose $x,y$ with $x dot y incl a$ satisfying $P$ and $P'$ respectively. Because $j$ preserves composition and extension, $j(x) dot j(y)=j(x dot y) incl j(a) incl r$, splitting $r$ in $Y$ into pieces that satisfy $j_! P$ and $j_! P'$. Conversely, suppose $r$ splits in $Y$ into two parts satisfying $j_! P$ and $j_! P'$. Choose witnesses $x$ for $P$ and $y$ for $P'$ in $X$ whose images $j(x)$ and $j(y)$ lie below those two parts. Then $j(x dot y)=j(x) dot j(y) incl r$. Since $r$ is valid, $j(x dot y)$ is valid in $Y$, so reflection of validity makes $x dot y$ valid in $X$. That product witnesses $j_!(P sep P')$ at $r$.

Finally, let $a$ witness $j_!(upd P)$ at $r$, and let $f$ be any frame compatible with $r$ in $Y$. Since $j(a) incl r$, we have $Valid_Y (j(a) dot f)$. The frame condition extracts both $Valid_Y (f)$ and $Valid_X (a dot p(f))$. Running the update in $X$ at $a$ against the projected frame $p(f)$ produces a witness $b$ for $P$ with $Valid_X (b dot p(f))$. Applying the frame condition in the opposite direction combines $Valid_Y (f)$ and $Valid_X (b dot p(f))$ into $Valid_Y (j(b) dot f)$. The image $j(b)$ satisfies $j_! P$ and supplies the required result. #qed

== Commutation of substitution with fixed points <indexed>

Many program specifications are families of assertions indexed by inputs and logical parameters. For example, a postcondition in context $Gamma$ belongs to $A^(Gamma times Val)$. Specializing it at $g$ amounts to precomposition with $v mapsto (g,v)$. When a family is defined by a fixed point, we would like to obtain the same result whether we specialize the equation before solving it or substitute into the solution afterwards.

For a substitution along $f : Delta -> Gamma$, the equation $f^* F(X)=G(f^* X)$ ensures that substituting into any fixed point of $F$ yields a fixed point of $G$. We still have to show that the image of a least or greatest fixed point is itself extremal. For this we need to transfer bounds from $A^Delta$ back to $A^Gamma$. The two adjoints of substitution let us transfer bounds in the directions needed for coinduction and induction.

We work in the function-space model of _Fibered Separation Logic_ @fsl[§§3–4]. Substitution $f^* P=P ∘ f$ admits both adjoints, matching the standard interpretation of quantification @fo. They take a join and a meet over each inverse image of $f$.
$ (exists_f X)(g) = ⋁_(f(d)=g) X(d), quad
  (forall_f X)(g) = ⋀_(f(d)=g) X(d). $
An empty inverse image yields bottom for $exists_f$ and top for $forall_f$. When $f$ is a projection, these operations recover ordinary existential and universal quantification over the omitted variable. The universal properties of joins and meets give the two adjunctions.
$ exists_f X <= Y quad "iff" quad X <= f^* Y, \
  f^* Y <= X quad "iff" quad Y <= forall_f X. $
In @closure the function $i mapsto q_i$ takes an instance of a proposed contract to its mask, call and postcondition. Several instances may give the same triple. The first adjunction lets us prove a bound on the join of their preconditions by checking the bound for each instance.

#prop[Substitution through a fixed point][
  Suppose $F$ and $G$ are monotone on $A^Gamma$ and $A^Delta$ respectively, and $f^* F(X)=G(f^* X)$ for all $X$. Then
  $ f^* (nu F)=nu G, quad f^* (mu F)=mu G. $
]

#proof The commuting equation gives one inequality for each fixed point. For the other we use the left adjoint to apply coinduction and the right adjoint to apply induction.

By the commuting equation, $f^* (nu F) = f^* F(nu F) = G(f^* (nu F))$ and similarly $f^* (mu F) = G(f^* (mu F))$. Since $nu G$ is the greatest fixed point of $G$ and $mu G$ is the least, we immediately get $f^* (nu F) <= nu G$ and $mu G <= f^* (mu F)$.

For the reverse inequality on the greatest fixed point, put $Y=nu G$. From the unit $Y <= f^* exists_f Y$ of the left adjunction, monotonicity of $G$ and the commuting equation give
$ Y=G(Y) <= G(f^* exists_f Y) = f^* F(exists_f Y). $
Transposing across the left adjunction turns this into $exists_f Y <= F(exists_f Y)$. Coinduction then gives $exists_f Y <= nu F$, which transposes back to $Y <= f^* (nu F)$.

For the least fixed point, put $Y=mu G$ and dualize with the right adjoint. From the counit $f^* forall_f Y <= Y$, monotonicity of $G$ and the commuting equation give
$ f^* F(forall_f Y)=G(f^* forall_f Y) <= G(Y)=Y. $
Transposing across the right adjunction gives $F(forall_f Y) <= forall_f Y$. Induction yields $mu F <= forall_f Y$, and transposing back gives $f^* (mu F) <= Y$. #qed

The equation $f^* F(X)=G(f^* X)$ must hold for the *entire* transformer, including every recursive occurrence. For example, @fig-step assigns a forked child its own mask and postcondition. Specializing the parent's parameters must also respect the recursive judgment for the child. Monotonicity of $F$ and $G$ alone cannot guarantee this.

== Frame preservation for fixed points and predicate transformers <frames>

In proving #rule-name[wp-post-frame] in @rules we showed that the operational transformer preserves a relation between two families of assertions. Induction and coinduction each require a bound on a single family. Two adjoint descriptions of the relation let us derive both bounds from the same one-step argument.

Let $D(i,j,R)$ relate two triples $i$ and $j$ of masks, expressions and postconditions with a frame $R$. Write $X carries Y$ when $X(i) sep R tack.r Y(j)$ holds for every triple $(i,j,R)$ in $D$. The operator $I(X)$ collects all ways of reaching $j$ from some $i$ with a frame $R$, while $U(Y)$ quantifies over all ways of leaving $i$ to reach some $j$ with a frame $R$.
$ I(X)(j) &eqdef exists i,R. med pure(D(i,j,R)) sep X(i) sep R, \
  U(Y)(i) &eqdef forall j,R. med pure(D(i,j,R)) => (R wand Y(j)). $
By @indexed and the adjunction between separating conjunction and the wand,
$ I(X) <= Y quad "iff" quad X carries Y quad "iff" quad X <= U(Y). $
On the left, unpacking the witness $(i,R)$ leaves $X(i) sep R tack.r Y(j)$ for the given triple. On the right, move $R$ into the wand before quantifying over $j$ and $R$.

#lemma[Preserving a frame][
  Let $F$ be monotone on the lattice of assertion families. If $X carries Y$ implies $F(X) carries F(Y)$ for every $X,Y$, then
  $ nu F carries nu F, quad mu F carries mu F. $
]

#proof The operator $I$ gives a post-fixed point for coinduction, and $U$ gives a pre-fixed point for induction.

Put $N=nu F$. Reflexivity of $I(N) <= I(N)$ translates across the left equivalence to $N carries I(N)$. Applying the one-step preservation hypothesis gives $F(N) carries F(I(N))$, and unfolding $N=F(N)$ turns this into $N carries F(I(N))$, or equivalently $I(N) <= F(I(N))$. Coinduction now yields $I(N) <= N$, which is $N carries N$.

For the least fixed point, put $M=mu F$ and use the right equivalence instead. Reflexivity of $U(M) <= U(M)$ translates to $U(M) carries M$. One-step preservation gives $F(U(M)) carries F(M)$, which by folding $F(M)=M$ reads $F(U(M)) carries M$, or equivalently $F(U(M)) <= U(M)$. Induction yields $M <= U(M)$, which is $M carries M$. #qed

*The frame-preserving core.* The algebraic core mentioned in @transport acts on individual elements of a resource algebra, extracting their duplicable part. A distinct construction acts on predicate transformers, enforcing locality by quantifying over all possible frames @fr. For a predicate transformer $V$ at a fixed expression and mask, define
$ core(V)(Phi) eqdef forall R. med R wand V(lambda v. med Phi(v) sep R). $
This is the order-theoretic instance of the frame-preserving core @fsl[§6.1], and it is the greatest transformer below $V$ that satisfies the frame law.

Taking $R=emp$ gives $core(V) <= V$.

To prove the frame law, suppose we hold $core(V)(Phi)$ together with a frame $R$. To establish $core(V)(lambda v. med Phi(v) sep R)$, fix any additional frame $S$ requested by the outer wand and instantiate the defining quantifier of $core(V)(Phi)$ at the combined frame $R sep S$. Associativity of separating conjunction gives
$ core(V)(Phi) sep R sep S tack.r V(lambda v. med (Phi(v) sep R) sep S). $
Moving $S$ into a wand and quantifying over it gives the desired frame law.

Finally, if a transformer $U <= V$ satisfies the frame law, then $U(Phi) sep R tack.r V(lambda v. med Phi(v) sep R)$ holds for every frame $R$. Transposing $R$ into the wand and quantifying over $R$ yields $U <= core(V)$.

Since @rules establishes the frame law for both $wp$ and $twp$, each is unchanged by taking its frame-preserving core. The construction here specializes to predicate transformers ordered by pointwise entailment. The more general universal property of @fsl[Cor. 6.12] concerns liftings of monads.

== Thread-pool termination under arbitrary interleavings <termination>

Strong termination in @adequacy covers the entire thread pool, including threads yet to be spawned. Induction on a total weakest precondition gives separate hypotheses for the residual expression and each new child. We need to combine them into a statement about executions in which the threads may interleave arbitrarily. To this end we introduce a least fixed point on whole thread pools and prove that we can combine the obligations for two pools by concatenating them.

*The pool termination assertion.* Annotate each thread with its postcondition. A step preserves the annotation of the scheduled thread and appends any forked children with annotation $forkpost$. Write $L$ for an annotated list and $poolstep$ for the lifted scheduling relation. Let $termpool=mu H$, where
$ H(X)(L) eqdef &forall sigma,L',sigma'. med pure((L,sigma) poolstep (L',sigma')) => \
    &quad S(sigma) wand fupd(top,emptyset) (fupd(emptyset,top) (S(sigma') sep X(L'))). $
The operator $H$ is monotone in $X$. A pool with no outgoing transitions satisfies $H(X)$ vacuously, even if a thread is stuck. The separate safety argument in @adequacy accounts for stuck threads and return values.

We need two properties of $termpool$. The first is strong induction,
$ H(X and termpool) <= X quad ==> quad termpool <= X. $
Monotonicity of $H$ gives $H(X and termpool) <= H(termpool)=termpool$. Combining that with the premise $H(X and termpool) <= X$ makes $X and termpool$ pre-fixed for $H$, so ordinary induction yields $termpool <= X$.

Second, $termpool$ is invariant under permutation. Apply strong induction to the assertion that every permutation of the current list satisfies $termpool$. Each step of a permuted list selects a specific thread occurrence, which we can locate in the original list even when two threads have identical expressions. Stepping that corresponding occurrence produces the same state change and the same children, leaving successor lists that are again permutations of each other. Under the two updates, the induction hypothesis applies to that permutation of the successor, and folding $H$ closes the step. Applying the same reasoning to the inverse permutation yields the reverse direction.

#lemma[Concatenation of terminating pools][
  $ termpool(L) sep termpool(R) tack.r termpool(L cat R). $
]

#proof A step of $R$ leaves $L$ unchanged and gives us no induction hypothesis about $L$. But if we induct on $R$ carrying only the folded assertion $termpool(L)$, we lose the hypothesis we need when $L$ eventually steps. We nest a strong induction on $R$ inside one on $L$, keeping the unfolded left premise across every step of $R$.

First, induct strongly on the left pool $L$ with the assertion
$ X(L) eqdef forall R. med termpool(R) wand termpool(L cat R). $
Write $D(L)$ for the premise $H(X and termpool)(L)$. It gives $X$ at each successor of $L$. We must combine $D(L)$ with a folded right pool $termpool(R)$ to obtain $termpool(L cat R)$.

Because $D(L)$ remains intact whenever $R$ steps, we choose the following strengthened assertion for an inner strong induction on $R$.
$ Y(R) eqdef forall L. med D(L) wand termpool(L cat R). $
The two induction hypotheses expect different inputs. The outer hypothesis $X(L')$ takes the folded assertion $termpool(R)$, whereas the inner hypothesis $Y(R')$ takes the left premise $D(L)$, including its induction hypothesis.

In the inner induction step, we hold $D(L)$ for the left pool and $H(Y and termpool)(R)$ for the right pool. Monotonicity of $H$ and folding $H(termpool)=termpool$ weaken $H(Y and termpool)(R)$ to $termpool(R)$ whenever we need the folded right pool. To establish $termpool(L cat R)$, unfold $termpool$ once and fix an arbitrary step of the combined pool $L cat R$ together with the state interpretation $S(sigma)$.

If a thread in $L$ steps, apply $D(L)$ to its transition in the left pool, framing the folded resource $termpool(R)$ across both updates. The updates restore $S(sigma')$ and deliver $(X and termpool)(L')$ for the new left pool $L'$. Extracting $X(L')$ and feeding the framed resource $termpool(R)$ to its wand yields $termpool(L' cat R)$. Any children spawned by the step sit at the end of $L'$, before $R$, whereas the combined scheduling rule appends them after $R$. Permutation invariance moves those children into the required positions.

If instead a thread in $R$ steps, apply $H(Y and termpool)(R)$ to its transition in the right pool, framing $D(L)$ across both updates. The updates restore $S(sigma')$ and deliver $(Y and termpool)(R')$ for the new right pool $R'$. Extracting $Y(R')$ and feeding the framed resource $D(L)$ to its wand yields $termpool(L cat R')$. Here any children spawned by $R$ already sit at the end of $R'$, so no permutation is needed.

Thus the inner induction gives $termpool(R) tack.r Y(R)$. Transposing the wand yields $D(L) tack.r X(L)$, as required by the outer induction. #qed

*Total correctness of singleton pools.* We connect per-thread total judgments to singleton pools by inducting on $twp$ to establish
$ twp_top e post(Phi) tack.r termpool([(e,Phi)]). $
The induction predicate demands the singleton assertion $termpool([(e,Phi)])$ at the full mask $top$ and holds trivially at every other mask. A singleton value has no step, so the assertion holds vacuously. For a non-value, every step of the singleton pool comes from a step of $e$. Applying the universal clause of @fig-step to that transition gives induction hypotheses for the residual expression and for every forked child, all at the full mask $top$, which supply their singleton pool assertions. Starting from the empty pool, which satisfies $termpool$ vacuously, repeated concatenation builds $termpool$ for the entire successor pool. The two updates and the restored state interpretation match $H$ exactly.

*Accessibility of configurations.* To erase the annotations, let $upright("map")(pi_1,L)$ project each expression out of its pair and write $upright("Acc")(T,sigma)$ for accessibility of the configuration $(T,sigma)$ under unannotated pool steps. We induct on $termpool$ with the following assertion at $L$.
$ forall sigma. med (W_top sep S(sigma)) wand pure(upright("Acc")(upright("map")(pi_1,L),sigma)). $
Quantifying over $sigma$ lets us apply the induction hypothesis in the state reached after a step, even when earlier threads have modified that state.

For the induction step, fix a state $sigma$ and supply $W_top sep S(sigma)$ to the wand. To establish accessibility of $(upright("map")(pi_1,L),sigma)$, consider an arbitrary step of the unannotated pool. Lift that transition to an annotated step from $(L,sigma)$ to $(L',sigma')$ by retaining the existing postconditions and assigning $forkpost$ to newly forked children.

Applying the $H$ premise to this lifted step and $S(sigma)$ yields two successive updates. Composing them and supplying $W_top$ produces a basic update, as in @adequacy. Realizing that update yields a valid resource satisfying $W_top sep S(sigma')$ alongside the induction hypothesis for $L'$. Instantiate this hypothesis at $sigma'$ and supply $W_top sep S(sigma')$ to its wand. We obtain accessibility of the unannotated successor $(upright("map")(pi_1,L'),sigma')$. Since every immediate successor is accessible, $(upright("map")(pi_1,L),sigma)$ is accessible as required.

== Resource algebras, BI, fixed points and program rules <ordinary>

*Core duplicability and standard algebras.* The resource algebra laws of @fig-ra imply that the core used in @assertions is duplicable. Applying the first core equation to $abs(a)$ and using the second gives $abs(a) dot abs(a) = abs(a)$.

The algebra $Ex(X)$ isolates exclusive ownership. Its elements are a unit, an element $ex(x)$ for each $x in X$, and an invalid conflict element. Any two nonunits compose to a conflict, including two copies of $ex(x)$, and every core is the unit. Because only the unit is compatible with $ex(x)$, its owner can change the value freely, giving $ex(x) leadsto ex(y)$. Full ownership of a heap cell shares this exclusion property, although the heap algebra of @heap also splits full permission into fractional shares.

Products and finite maps combine several kinds of ghost state with independently named instances. In a product, all operations and validity act componentwise. In a finite partial map $K fmap M$, absence acts as the unit at each key, overlapping entries combine with the operation of $M$, and the core preserves the domain while taking the core of each payload. Admitting maps of arbitrary support as elements and enforcing finite support through validity works because the domain of a composition is the union of the two domains, so every factor of a valid map retains finite support.

An exclusive authority $auth a$ records a global state. Local fragments $frag b$ combine by the monoid operation. The standard inclusion construction requires $Valid(a)$ and $b incl a$ when an authority is present, and $Valid(b)$ when it is absent, while two authorities conflict. The heap in @heap uses a variant where the authority fixes each cell's contents and the fragments bound readers' shares.

*Separating adjunction.* The wand clause of @fig-bi gives
$ P sep Q tack.r R quad "iff" quad P tack.r Q wand R. $
Forward, suppose $r ⊨ P$, $s ⊨ Q$, and $r dot s incl t$. Then $t$ witnesses $P sep Q$, so the left entailment gives $t ⊨ R$, establishing $r ⊨ Q wand R$. Conversely, if $t ⊨ P sep Q$, a split $r dot s incl t$ satisfies $r ⊨ P$ and $s ⊨ Q$. The right entailment at $r$ gives $r ⊨ Q wand R$, and feeding $s$ into that wand yields $t ⊨ R$. Separating conjunction with a fixed $Q$ is thus a left adjoint and preserves arbitrary joins, and by commutativity the same holds in the other argument.

*Basic updates.* The update clause of @fig-bi quantifies over the same frames as the algebraic update in @fig-ra. If $r incl s$, any frame compatible with $s$ is compatible with $r$, so a witness at $r$ serves at $s$, leaving explicit upward closure redundant. For introduction, choose the original resource. For composition, apply both updates against the same external frame. To frame $Q$, absorb $Q$'s resource into the external frame and recombine it with the result. Finally, if $a incl r$, every frame compatible with $r$ is compatible with $a$, so the witness for $a leadsto B$ also witnesses the update of $Own(a)$.

*Fixed points and induction.* For completeness we justify the Knaster–Tarski construction @tarski in @pure-programs. Let $m$ be the meet of all $X$ such that $F(X) <= X$. For each such $X$, monotonicity gives $F(m) <= F(X) <= X$, whence $F(m) <= m$. Applying monotonicity again yields $F(F(m)) <= F(m)$. Thus $F(m)$ itself belongs to the defining set, so $m <= F(m)$. This proves that $m=mu F$. The dual argument identifies the join of all $X$ satisfying $X <= F(X)$ with $nu F$. The two bounds we use below follow directly from the meet and join.
$ F(X) <= X ==> mu F <= X, quad X <= F(X) ==> X <= nu F. $

*Weakest precondition rules.* The following derivations apply to both $J=wp$ and $J=twp$, using the same judgment throughout each rule of @fig-wp-rules. At a value, #rule-name[wp-unfold] gives #rule-name[wp-val]. Introducing the update proves the return rule. To derive #rule-name[wp-update], compose the additional update with the one on the postcondition of a value. At a non-value, frame the state interpretation through the additional update and compose it with the opening update.

Rules #rule-name[wp-pure] and #rule-name[wp-fork] follow by unfolding once. A pure step has the unique physical outcome $(e',sigma,[])$ from $(e,sigma)$ in every state $sigma$. Lowering the mask from $msk$ to $emptyset$ leaves permission to restore $msk$. Existence of the transition gives reducibility, uniqueness leaves one outcome, and we return the unchanged state interpretation with the residual judgment. For a fork with unique physical outcome $(v,sigma,[a])$, the same argument hands the given judgment to the child and discharges the parent by the value rule.

Rule #rule-name[wp-post-frame] (@frames) lets a caller combine a frame $R$ with $Phi(v)$ to derive $Psi(v)$, even when the callee spawns children. Taking $R=emp$ gives monotonicity in the postcondition, choosing $Psi(v)=Phi(v) sep R$ gives the usual frame rule, and choosing $R=forall v. med Phi(v) wand Psi(v)$ yields #rule-name[wp-wand].

For #rule-name[wp-bind], take an evaluation context $K$ as in @rules. In the partial case, set $Psi(v)=wp_msk K[v] post(Phi)$ and enlarge $wp$ by allowing $wp_msk a post(Psi)$ as an alternative at each index $(msk,K[a],Phi)$. Original alternatives satisfy the one-step condition by monotonicity. For a new alternative, a value $a$ unfolds to a same-mask update of the desired judgment, which we absorb by composing updates. For a non-value $a$, lifting gives progress and reflection reduces each step of $K[a]$ to the hole, where a new alternative covers the main residual and original alternatives cover spawned children. The enlarged family is post-fixed, so coinduction yields the rule.

For total correctness, use induction. Define $Psi$ using $twp$ and strengthen the family at $(msk,a,Psi)$ by conjoining $twp_msk K[a] post(Phi)$. A one-step proof for the strengthened family entails the original conjunct by monotonicity. For the added conjunct, we compose updates at a value. At a non-value, lifting gives progress and reflection reduces each step to the hole, where the strengthened conjunct covers the main residual and original judgments cover spawned children. The strengthened family is pre-fixed, so induction proves the total rule.

== Registry allocation and mask update laws <registry-proof>

*Registry representation and tokens.* In Lean we represent the invariant table of @satisfaction by a relation. Validity ensures functionality and finite support, so we can use the relation as a finite table without assuming decidable equality of formulas.

Enabled tokens may cover infinite sets of names, including $top$, so we can initialize the full mask. Disabled tokens have finite support. Even in the presence of an arbitrary compatible frame, we can therefore choose a name outside both the existing table and the disabled support of the frame.

*Fresh name allocation.* Given $tableauth(t)$, we can extend $t$ at a fresh name $iota in ns^arrow.t$ with code $c$, obtaining $handle(iota,c)$ and $dis(iota)$. Fix any compatible frame. It contains no second table authority, and all of its handles agree with $t$. Both the domain of $t$ and the disabled support of the frame are finite, whereas $ns^arrow.t$ is infinite. Choosing $iota$ outside their union preserves handle agreement and sets the disabled count at $iota$ to one without touching any enabled token. The new $dis(iota)$ and supplied $den(c)$ form the closed branch of the new row in $W$, leaving the mask and existing rows untouched, so
$ den(c) tack.r fupd(msk) always den(rawinv(ns,c)). $
An invariant can therefore be allocated even when the mask forbids opening it.

*Derivation of mask laws.* Framing $W_msk$ around a basic update proves #rule-name[fup-upd], which yields $P tack.r fupd(msk) P$. For #rule-name[fup-trans], feed the output $W_msf$ of the first fancy update into the wand of the second and compose the underlying basic updates. Rules #rule-name[fup-mono] and #rule-name[fup-frame] follow directly from monotonicity and framing for basic updates.

For #rule-name[fup-intro-mask], split off $en(msk without msf)$ and keep it in the restoring wand. Applying the wand to $W_msf$ recombines the disjoint tokens into $en(msk)$. For #rule-name[fup-mask-frame], assume $msk inter D=emptyset$. Split the input into $W_msk$ and $en(D)$ and frame $en(D)$ across the inner update. When it finishes, $W_msf$ coexists with $en(D)$, so the enabled-token law proves $msf inter D=emptyset$, discharging the implication's hypothesis. Recombine the tokens into $en(msf union D)$.
