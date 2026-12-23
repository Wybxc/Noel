#import "layout.typ": *
#import "symbols.typ": *

= Assertions and their representations <base>

A lock can protect a memory cell together with a reusable contract for an operation on the cell. If the lock handle supplies the contract each time we acquire the lock, a formula describing the cell alone can suffice.

The receipts in the job slot ask more of the same formula language. When we bring two receipts for the same name together, agreement on the stored formulas must force the two assertions to coincide on *every* valid resource. To see what separates these two uses of a formula, we need to look closely at what it means for an assertion to hold.

== Interpreting assertions on resources <assertions>

Fix a resource algebra $M$. The semantic assertion space $A=asrt(M)$ consists of predicates on valid resources that are closed upwards under $incl$. We write $r ⊨ P$ when $P$ holds at $r$. Entailment is simply inclusion of predicates, so mutual entailment gives equality. That extensionality is what lets us rewrite a precondition even when it sits inside a callback contract.

#formal(<fig-bi>)[Satisfaction in the affine model. The variables $r,s,t$ range over valid resources, while the frame $f$ ranges over all of $M$.][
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

The logic of bunched implications (BI) @bi gives us two ways to use a resource in a proof. To establish $P and Q$, we test both conjuncts on the entire resource. To establish $P sep Q$, we split out compatible parts for $P$ and $Q$ whose product lies below the current resource. Upward closure lets us discard either part. Hence $P sep Q tack.r P$, and the unit $emp$ holds everywhere. We call this property *affineness*.

The two implications in @fig-bi mirror that split. In the satisfaction clauses, $⊨$ binds the whole assertion on its right. Ordinary implication tests extensions of the current resource that satisfy the antecedent. The separating implication, or wand, lets a caller contribute a separate resource for the antecedent, yielding the adjunction
$ P sep Q tack.r R quad "iff" quad P tack.r Q wand R. $
In the forward direction, suppose $r ⊨ P$, $s ⊨ Q$, and $r dot s incl t$. Then $t$ witnesses $P sep Q$, so the left entailment yields $t ⊨ R$, which establishes $r ⊨ Q wand R$. Conversely, if $t$ satisfies $P sep Q$, we have a split $r dot s incl t$ with $r ⊨ P$ and $s ⊨ Q$. Applying the right entailment at $r$ gives $r ⊨ Q wand R$, and feeding $s$ into that wand yields $t ⊨ R$. Thus separating conjunction with a fixed $Q$ is a left adjoint and preserves arbitrary joins. By commutativity the same holds in the other argument.

Persistence lets us recover a split even when our proofs of the two conjuncts used the same resource. Suppose $r$ satisfies $always P and Q$. By idempotence of the core, $abs(r)$ already witnesses $always P$. Since $abs(r) dot r=r$, the entire resource $r$ remains available for $Q$. Hence
$ always P and Q tack.r always P sep Q. $
This is how the winning worker can keep a receipt while using the resource it names. Soon we will use the same argument to initialize an invariant without duplicating its contents. For two arbitrary assertions the argument breaks down, since neither conjunct is guaranteed to survive taking the core.

*Basic updates.* The update clause of @fig-bi quantifies over the same frames as the algebraic update in @fig-ra. If $r incl s$, any frame compatible with $s$ is also compatible with $r$, so a witness for the update at $r$ serves at $s$ as well. This is why taking an explicit upward closure in the Lean definition leaves the clause unchanged.

#lemma[Basic updates][
  We have $P tack.r upd P$, $upd (upd P) tack.r upd P$, and $upd P sep Q tack.r upd (P sep Q)$. Further, $a leadsto B$ implies
  $ Own(a) tack.r upd exists b in B. med Own(b). $
]

#proof For introduction, choose the original resource as the result. For composition, apply both updates against the same external frame. To frame $Q$, absorb $Q$'s part of the resource into the external frame of the update and recombine it with the resulting resource. Finally, if $a incl r$, every frame compatible with $r$ is compatible with $a$, so the witness supplied by $a leadsto B$ also witnesses the update of $Own(a)$. #qed

*Families of assertions and fixed points.* Arbitrary intersections and unions preserve upward closure, so they interpret universal and existential quantification and turn $A$ into a complete lattice. For any index type $Gamma$, the space $A^Gamma$ of assertion families inherits the order and all BI connectives pointwise. A postcondition in $A^Val$, for instance, simply assigns an assertion to each return value. That pointwise view is enough for the program logic itself. We develop the fuller account of substitution and quantification in @indexed.

We write $<=$ for entailment in a lattice of assertions and for pointwise entailment between families. Our abstract results below assume a complete BI, with affineness, persistence, and update operations as additional hypotheses wherever they are needed. For any monotone endomap $F$, the Knaster–Tarski theorem @tarski yields least and greatest fixed points,
$ mu F = ⋀ \{X med bar.v med F(X) <= X\}, quad
  nu F = ⋁ \{X med bar.v med X <= F(X)\}. $
If $m$ is the displayed meet, monotonicity gives $F(m) <= F(X) <= X$ for every $X$ in the set. Thus $F(m) <= m$, which places $F(m)$ back in the set and gives $m <= F(m)$. The dual argument verifies the equation for $nu F$. From these definitions we obtain the principles of induction and coinduction,
$ F(X) <= X ==> mu F <= X, quad X <= F(X) ==> X <= nu F. $
Neither principle assumes continuity or any bound on the number of iterations.

== Denotation and exact representability <representable>

For the specific resource algebra $R_Sigma$ of @fig-codes, the semantic assertion space is $iProp_Sigma$. We interpret stored formulas in $iProp_Sigma$ by recursion on their tree structure. Pure leaves, conjunction, disjunction, separating conjunction, the wand, and the box take the semantic meanings just defined. A binder takes the meet or join over the denotations of its children, as in
$ den(c wand d) = den(c) wand den(d), quad
  den(forall n. med b(n)) = forall n. med den(b(n)). $

Two clauses deserve a closer look. Let $j$ include the user component in $R_Sigma$, and write $handle(iota,c)$ for the persistent claim that the invariant registry maps name $iota$ to code $c$. Then
$ den(atom(o,k)) &= Own(j(emit_(C_Sigma) (o,k))), \
  den(rawinv(ns,c)) &= exists iota in ns^arrow.t. med handle(iota,c). $
Both clauses use the children's *codes* directly. In particular, a claim about an entry tells us which formula to interpret when we open the invariant. It gives us no ownership of the resources satisfying that formula.

An assertion $P$ is *exactly representable* when $den(c)=P$ for some formula $c$. Equality here means equality of predicates on all valid resources. To represent an existential over natural numbers, for example, we pick a representing formula for each instance and apply the existential binder to get the desired equality.

A pure leaf may contain any mathematical proposition, but its truth is independent of the current resource. Likewise, the grammar has no syntactic constructor for a general semantic quantifier over assertions or for a weakest precondition. Even so, a *particular* assertion of either shape may happen to equal the denotation of some formula. That difference between a uniform constructor and a proof tailored to one assertion will matter when we store a callback.

== Representability relative to a supporting assertion <storage>

Let $always Q$ be the reusable contract in our lock example. Each thread that acquires the lock should be able to invoke the same verified operation on the protected cell. Writing a stored formula for the cell is straightforward, whereas representing $always Q$ directly can be difficult, especially if $Q$ quantifies over arbitrary postconditions.

The client already holds a proof of $always Q$, however, and can keep it inside the persistent handle shared with other threads. When a thread opens the invariant, it pairs the cell from the invariant with the contract from its handle. When it closes the invariant, it puts back the cell and keeps the contract. The stored code in the registry needs to account only for the cell.

In general the handle must carry a two-way translation between the assertion $P$ used by clients and the denotation $den(c)$ of the code $c$ stored in the registry. To state that translation inside the logic, we use the separating equivalence of Iris @ibi,
$ (P wandboth Q) eqdef (P wand Q) and (Q wand P). $
Mutual entailment $P both Q$ is a statement about all resources. A pair of wands is itself an assertion, so it may hold only on resources that supply extra evidence. Placing that pair under a box makes the translation reusable at every opening and closing of the invariant. To apply either wand we must still supply its input.

We say that $P$ is *representable under support $H$* when
$ store(P,H). $
Notice where the existential sits. Because it lies inside the entailment, two different resources satisfying $H$ may justify different choices of $c$. Once an invariant is installed, however, its code is fixed, so the boxed conversion must work with that same $c$ on every subsequent opening.

#formal(<fig-storage>)[Supported representations. In #rule-name[pack], the same code appears in the reusable conversion and in the initial invariant body.][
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

In the lock example, #rule-name[support] in @fig-storage lets us represent $always Q$ by the pure formula for truth. The forward wand simply discards the contract, and the backward wand recovers $always Q$ from the persistent evidence kept in the handle. That proof works for every assertion $Q$. Attempting the same trick for an exclusive cell fails immediately, because recovering full ownership would require extracting it from the core of the resource, where no exclusive ownership remains.

So far we have seen how to open and close an invariant once it is in place. To install it we must also supply its initial body. In the lock example, one resource contains both the contract and the cell, so demanding two separate copies of $H$ would block installation altogether.

#lemma[Packing the initial body][
  If $store(P,H)$ and $H tack.r P$, then
  $ H tack.r exists c. med codec(P,c) sep den(c). $
]

#proof Fix a resource satisfying $H$. From the two assumptions, that resource satisfies $P$ and yields a code $c$ equipped with a persistent conversion. At first we hold both facts in additive conjunction, because both come from the same resource. The core argument of @assertions separates the boxed conversion from $P$. We keep one copy of the conversion and apply its forward wand to $P$, producing $den(c)$ as the initial body. #qed

In particular, whenever $P$ has an exact representation, we can take $H=P$ even if $P$ cannot be duplicated. The proof duplicates only the boxed conversion.

*Composing representations.* Given conversions for $P$ and $Q$ under a common support, we can combine their codes $c$ and $d$ under $sep$, $and$, $or$, and $wand$ to represent the corresponding compound assertions.

The interesting case is the wand, since the conversion for the antecedent runs backwards. To turn a resource for $P wand Q$ into one for $den(c wand d)$, which is $den(c) wand den(d)$, we accept a resource for $den(c)$, convert it *back* into $P$, apply the original wand to obtain $Q$, and convert that result into $den(d)$. To go the other way we reverse both conversions. For separating conjunction we can also combine separate supports using $sep$. That justifies the lock example formally, pairing a code for the cell with the pure formula for truth.

For a natural-number binder, it suffices to have $store(P(n),H)$ for every $n$. At any resource satisfying $H$, we choose a code for each index $n$. Because all of the resulting persistent conversions hold at the same core, we can convert both the universal and the existential formula in either direction. When each instance needs its own support $H(n)$, the assertion $forall n. med H(n)$ suffices. An existential support would ordinarily supply evidence for only a single index. A client that increments a shared counter from $7$ to $8$, for instance, must close the invariant at $8$ even though the counter was initialized at $7$.

*When support vanishes.* Supported representation solves the lock problem precisely because the handle can supply extra evidence. When we strip that support away and require $store(P,emp)$, the existential inside the entailment still looks as though it could pick a different code $c$ for each resource. The unit $eps$ of the resource algebra removes that freedom.

#theorem[Empty support][
  In the model of upward-closed predicates on valid resources, an assertion has a representation with empty support if and only if it has an exact representation.
  $ (tack.r exists c. med codec(P,c)) quad "iff" quad exists c. med den(c)=P. $
]

#proof Evaluate the entailment at the valid unit $eps$. That yields a single code $c$ whose boxed conversion holds at $eps$. Every valid resource extends $eps$, so the same conversion holds everywhere. Eliminating the box gives both wands at $eps$. Now let $r$ be any valid resource satisfying $P$. Because $eps dot r=r$, we can pass $r$ to the forward wand and conclude that $r$ satisfies $den(c)$. The backward wand gives the reverse inclusion, and extensionality yields $den(c)=P$.

Conversely, if $c$ denotes $P$, both wands are identity wands. They hold at the core of every resource, so the boxed conversion requires no support. #qed

== Exact representation and saved propositions <receipts>

In the job slot, the winning worker has a grant for some $Q$ and a callback contract requiring some $P$. The worker must identify the two assertions before it can invoke the callback. The lock example shows why agreement on the codes alone would be too weak. Two different contracts $always Q_1$ and $always Q_2$, each with itself as support, can use the very same formula for truth. For receipts we therefore insist on exact representations, which the empty-support theorem lets us obtain from $store(P,emp)$.

For each assertion $P$, choose a formula $c_P$ with $den(c_P)=P$ whenever such a formula exists. To keep the choice function total, use a fixed fallback such as the formula for false, and verify the denotation explicitly inside the receipt. Suppressing the singleton argument of the family in @arities, define
$ (gamma saved P) eqdef pure(den(c_P)=P) and ghost(ag(c_P),gamma). $
The pure check rules out a receipt for an unrepresentable assertion. Because the check is a pure leaf and the ownership claim is a resource atom, the receipt itself is exactly representable. It is also persistent, since $ag(c_P)$ is its own core.

#prop[Saved propositions][
  Suppose the signature contains a bank for saved propositions. From $tack.r exists c. med codec(P,c)$ we obtain $tack.r upd exists gamma. med gamma saved P$. At any name $gamma$,
  $ (gamma saved P) sep (gamma saved Q) tack.r pure(P=Q). $
]

#proof By the empty-support theorem, $c_P$ denotes $P$. Allocating a fresh agreement element as in @banks therefore gives both conjuncts of the receipt. For agreement, validity of the two fragments at $gamma$ forces $c_P=c_Q$. Taking denotations and applying both pure checks yields $P=Q$. #qed

The same proof handles an $I$-indexed predicate whenever every instance has an exact representation. Agreement on a single element of $Agree(I -> C_Sigma)$ identifies the entire family of codes, and hence the assertions at every index.

In the job slot this argument has two uses. At allocation, the producer recovers evidence of exact representability from the receipt and uses it to encode the occupied branch of the invariant. At invocation, the worker pairs its receipt with the receipt in the offer, uses agreement to conclude $P=Q$, and rewrites the callback's precondition by extensionality. The grant supplies the actual resource for that precondition. To explain why the worker can rely on the callback contract itself, we turn next to the semantics of programs.
