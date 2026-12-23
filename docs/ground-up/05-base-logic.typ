#import "layout.typ": *
#import "symbols.typ": *

= Assertions and their representations <base>

With the resource algebra fixed, we can interpret a formula as a predicate on resources. How closely must that predicate match the assertion a client wants to use? A saved proposition must identify the assertion wherever two receipts meet. An invariant can also draw on evidence retained by the thread that created it.

== Interpreting assertions on resources <assertions>

Fix a resource algebra $M$. The elements of $A=asrt(M)$ are predicates on valid resources, closed upwards under $incl$. We write $r ⊨ P$ when $P$ holds at $r$. Entailment is inclusion of predicates, so mutual entailment implies equality. In particular, we can use such an equality to rewrite a precondition even when it occurs inside a callback contract.

#formal(<fig-bi>)[Satisfaction in the affine model. The variables $r,s,t$ range over valid resources. A frame $f$ ranges over all of $M$.][
  *Entailment and ownership*
  $ P tack.r Q &quad "iff" quad forall r. med r ⊨ P ==> r ⊨ Q \
    r ⊨ emp &quad "always" \
    r ⊨ pure(phi) &quad "iff" quad phi \
    r ⊨ Own(a) &quad "iff" quad a incl r $
  *Implication, separation and persistence*
  $ r ⊨ P => Q &quad "iff" quad forall s. med r incl s ==> (s ⊨ P ==> s ⊨ Q) \
    r ⊨ P sep Q &quad "iff" quad exists s,t. med s dot t incl r and s ⊨ P and t ⊨ Q \
    r ⊨ P wand Q &quad "iff" quad forall s,t. med r dot s incl t and s ⊨ P ==> t ⊨ Q \
    r ⊨ always P &quad "iff" quad abs(r) ⊨ P $
  *Basic update*
  $ r ⊨ upd P quad "iff" quad
    forall f. med Valid(r dot f) ==> exists t. med Valid(t dot f) and t ⊨ P $
]

The logic of bunched implications (BI) @bi lets us distinguish two ways of using the same resource. To establish $P and Q$ we may test $P$ and $Q$ on the whole resource. To establish $P sep Q$ we must find compatible parts for the two assertions. Since the resource may extend the product of those parts, we are free to discard either of them. Thus $P sep Q tack.r P$, and the unit $emp$ holds everywhere. We call this property *affineness*.

The two implications in @fig-bi reflect the same distinction. In the satisfaction clauses $⊨$ takes the whole assertion on its right. Ordinary implication tests extensions that themselves satisfy the antecedent. The wand allows a caller to supply a separate resource for that antecedent, giving the adjunction
$ P sep Q tack.r R quad "iff" quad P tack.r Q wand R. $
Indeed, if an extension contains resources for $P$ and $Q$, the left entailment yields $R$ there. Conversely, given a split witnessing $P sep Q$, the right entailment gives a wand on the first part that applies to the second. It follows that separating conjunction preserves arbitrary joins in either argument.

The core explains a useful exception to the need for a split. Suppose $r$ satisfies $always P and Q$. Idempotence of the core lets us reserve $abs(r)$ for $always P$. Since $abs(r) dot r=r$, we can still use all of $r$ for $Q$. Hence
$ always P and Q tack.r always P sep Q. $
This is how the winning worker can keep a receipt and use the resource it names. The argument would fail for two arbitrary assertions.

*Basic updates.* The last clause of @fig-bi quantifies over the same frames as the algebraic update in @fig-ra. If $r incl s$, any frame compatible with $s$ is compatible with $r$, so a witness for the update at $r$ also suffices at $s$. This proves upward closure and explains why the explicit upward closure in the Lean definition does not affect the clause.

#lemma[Basic updates][
  We have $P tack.r upd P$, $upd (upd P) tack.r upd P$, and $upd P sep Q tack.r upd (P sep Q)$. Further, $a leadsto B$ implies
  $ Own(a) tack.r upd exists b in B. med Own(b). $
]

#proof For introduction choose the original resource as the result. For composition apply both updates to the same frame. To frame $Q$, include its part of the resource in the external frame of the update and recombine it with the result. Finally, if $a incl r$, every frame compatible with $r$ is compatible with $a$, so the witness supplied by $a leadsto B$ also witnesses the update of $Own(a)$. #qed

*Families of assertions.* Arbitrary intersections and unions preserve upward closure. They interpret universal and existential quantification and make $A$ a complete lattice. The space $A^Gamma$ of assertion families inherits the order and BI operations pointwise. For example, a postcondition in $A^Val$ assigns an assertion to each return value. This elementary observation suffices for the construction of the program logic. We develop the more general account of substitution and quantification in @indexed.

We use $<=$ for entailment in a lattice of assertions and for pointwise entailment between families. The abstract results below assume a complete BI, with affineness, persistence and update operations as additional hypotheses wherever they are used. For any monotone endomap $F$, the Knaster–Tarski theorem @tarski gives
$ mu F = ⋀ \{X med bar.v med F(X) <= X\}, quad
  nu F = ⋁ \{X med bar.v med X <= F(X)\}. $
For example, if $m$ is the displayed meet, monotonicity yields $F(m) <= F(X) <= X$ for each member $X$ of the set. Hence $F(m) <= m$, so $F(m)$ itself belongs to the set and $m <= F(m)$. The dual argument establishes the equation for $nu F$. We will use the corresponding principles of induction and coinduction,
$ F(X) <= X ==> mu F <= X, quad X <= F(X) ==> X <= nu F. $
Neither argument requires continuity or a bound on the number of iterations.

== Denotation and exact representability <representable>

For the particular algebra $R_Sigma$ of @fig-codes, the semantic assertion space is $iProp_Sigma$. We interpret formulas in this space by recursion on the tree. Pure leaves, conjunction, disjunction, separating conjunction, the wand and the box have the meanings just given. A binder takes the meet or join of the denotations of all its children. For example,
$ den(c wand d) = den(c) wand den(d), quad
  den(forall n. med b(n)) = forall n. med den(b(n)). $

In the remaining two clauses the distinction between a formula and its denotation matters. Let $j$ include the user component in $R_Sigma$, and write $handle(iota,c)$ for a persistent claim that the registry maps name $iota$ to code $c$. Then
$ den(atom(o,k)) &= Own(j(emit_(C_Sigma) (o,k))), \
  den(rawinv(ns,c)) &= exists iota in ns^arrow.t. med handle(iota,c). $
The operation receives the children's *codes*, just as the registry claim refers to the code stored at a particular name. For example, knowing that a registry entry exists tells us which formula we should interpret when opening the invariant. Possessing that knowledge alone gives no right to the resources satisfying the formula.

An assertion $P$ is *exactly representable* if $den(c)=P$ for some formula $c$. Equality here is equality of predicates on all valid resources. To represent an existential over natural numbers, for instance, choose a representing formula for each instance. The interpretation of the existential binder gives the desired equality.

The grammar contains arbitrary pure propositions, but their truth is independent of the current resource. This limits what we can encode through a pure leaf. Likewise there is no constructor for an arbitrary semantic quantifier over assertions or for a weakest precondition. A particular assertion of either form might still be equal to the denotation of a formula. The distinction between a general construction and a proof for one assertion will matter when we store a callback.

== Representability relative to a supporting assertion <storage>

Suppose a client puts a cell under a lock and wants each thread that acquires the lock to use the same verified operation on the cell. The lock can protect the cell together with the persistent contract $always Q$ of that operation. Although the cell has a simple representation, finding a formula for the contract could be much harder, particularly if it quantifies over arbitrary postconditions.

The client already has a proof of $always Q$, however, and can retain it in the persistent handle it gives to other threads. On opening the invariant a thread combines the cell supplied by the invariant with the contract supplied by the handle. On closing, it returns the cell and keeps the contract. The stored formula therefore needs to account only for the cell.

What the handle must retain in general is a way to convert the assertion used by clients into the one in the registry and back again. We use the separating equivalence of Iris @ibi,
$ (P wandboth Q) eqdef (P wand Q) and (Q wand P). $
The difference from $P both Q$ is important. Mutual entailment is a statement about all resources. A pair of wands is itself an assertion and may hold only on resources that supply extra information. By putting the pair under a box we make that information available at every opening and closing. Applying either wand still requires its input.

We say that $P$ is *representable under support $H$* when
$ store(P,H). $
The existential is inside the entailment. Two resources satisfying $H$ may justify different choices of $c$, but for each installed invariant the conversion must work with the same code every time the invariant is opened.

#formal(<fig-storage>)[Supported representations. In #rule-name[pack] the same witness serves for the persistent conversion and the initial invariant body.][
  *Conversion and support*
  $ (P wandboth Q) eqdef (P wand Q) and (Q wand P) $
  $ store(P,H) $
  *Consequences*
  #named-rules(
    ("exact", $(store(P,emp)) quad "iff" quad exists c. med den(c)=P$),
    ("support", $store(always P,always P)$),
    ("pack", $store(P,H) quad quad H tack.r P$, $H tack.r exists c. med codec(P,c) sep den(c)$),
  )
]

For the lock example, #rule-name[support] in @fig-storage lets us represent $always Q$ by the pure formula for truth. One direction of the conversion discards the contract. The other recovers $always Q$ from the persistent evidence retained in the handle. This construction works for every $Q$. Trying the same proof for an exclusive cell would require recovering full ownership from the core of the resource, where no such ownership remains.

With empty support the existential still appears to allow the choice of code to depend on the current resource. The unit of the algebra rules out any need for such a choice.

#theorem[Empty support][
  In the model of upward-closed predicates on valid resources, an assertion has a representation with empty support if and only if it has an exact representation.
  $ (tack.r exists c. med codec(P,c)) quad "iff" quad exists c. med den(c)=P. $
]
#proof Evaluate the entailment at the valid unit $eps$. It gives one code $c$ for which the boxed conversion holds at $eps$. Every valid resource extends $eps$, so that same conversion holds everywhere. In particular, after eliminating the box we have both wands at the unit. Given any valid $r$ satisfying $P$, we can supply $r$ to the first wand since $eps dot r=r$. Thus $r$ satisfies $den(c)$. The other wand gives the converse implication, and extensionality yields $den(c)=P$.

Conversely, if $c$ denotes $P$, both wands are identity wands. They hold at the core of every resource, so the boxed conversion needs no support. #qed

*Installing the initial body.* A conversion tells us how to use the invariant once it exists. To create it, we also have to supply its initial contents. In the lock example the same resource includes the contract and the cell. Requiring two separate copies of that resource would make installation impossible.

#lemma[Packing the initial body][
  If $store(P,H)$ and $H tack.r P$, then
  $ H tack.r exists c. med codec(P,c) sep den(c). $
]
#proof Fix a resource satisfying $H$. It satisfies $P$ and supplies a code $c$ with a persistent conversion. At first these facts hold in additive conjunction, since we obtained both from the same resource. The core argument of @assertions lets us separate the boxed conversion from $P$. We keep one copy of the conversion and apply its forward wand to $P$, obtaining $den(c)$ for the initial body. #qed

In particular, if $P$ has an exact representation, we can take $H=P$ even when the resource cannot be duplicated. The proof duplicates only the conversion.

*Composing representations.* Given conversions for $P$ and $Q$ under common support, we can combine their codes under $sep$, $and$, $or$ and $wand$. The wand is instructive. To encode $P wand Q$ we first convert a resource for the code of $P$ *back* into $P$, apply the original wand, and convert its output into the code of $Q$. The converse uses the opposite directions. For separating conjunction we can also combine separate supports using $sep$. This justifies the lock example formally, using a code for the cell together with the pure formula for truth.

For a natural-number binder it suffices to have $store(P(n),H)$ for every $n$. At any resource satisfying $H$, choose a code for each index. All the persistent conversions hold at the same core, so we can convert both the universal and the existential formula in either direction. If an instance needs its own support $H(n)$, the assertion $forall n. med H(n)$ suffices. An existential support would generally provide evidence for only one index. For instance, a client that changes a shared counter from $7$ to $8$ must be able to close the invariant at $8$, even if the counter was initialized at $7$.

== Exact representation and saved propositions <receipts>

In the slot proof, the worker has a grant for some $Q$ and the callback requires some $P$. The worker must identify the two assertions before it can apply the callback contract. Even if both parties had chosen the same code, conversions justified by their respective supports would establish no general equality of predicates. An exact representation gives precisely the equality we need.

Choose $c_P$ with $den(c_P)=P$ whenever such a formula exists. To make the choice function total we use a fixed fallback, say the formula for false, and check the denotation explicitly in the definition. Suppressing the singleton argument of the family in @arities, define
$ (gamma saved P) eqdef pure(den(c_P)=P) and ghost(ag(c_P),gamma). $
The pure check rules out a receipt for an unrepresentable assertion. Since the check is a pure leaf and the ownership assertion is a resource atom, the receipt itself has an exact representation. It is persistent because $ag(c_P)$ is its own core.

#prop[Saved propositions][
  Suppose the signature contains a bank for saved propositions. From $tack.r exists c. med codec(P,c)$ we obtain $tack.r upd exists gamma. med gamma saved P$. At any name $gamma$,
  $ (gamma saved P) sep (gamma saved Q) tack.r pure(P=Q). $
]
#proof By the empty-support theorem, $c_P$ denotes $P$. Allocating a fresh agreement element as in @banks thus gives both conjuncts of the receipt. For agreement, validity of the two fragments at $gamma$ implies $c_P=c_Q$. Taking denotations and using the two checks gives $P=Q$. #qed

The same proof works for an $I$-indexed predicate when every instance has an exact representation. Agreement on a single element of $Agree(I -> C_Sigma)$ identifies the entire family of codes, and hence the assertions at every index.

For the job slot this argument has two uses. At allocation the producer can recover evidence of exact representability from the receipt and use it to encode the occupied branch of the invariant. At invocation the worker uses agreement to rewrite the precondition. The grant supplies the input. To explain why the worker can rely on the contract itself, we now turn to the semantics of programs.
