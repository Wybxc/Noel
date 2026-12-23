#import "layout.typ": *
#import "symbols.typ": *

= The base logic and representability <base>

== A complete BI of assertions <assertions>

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

The logic of bunched implications (BI) distinguishes sharing a resource between two tests from splitting it between two owners @bi. Fix an algebra $M$ and let $A=asrt(M)$. An element of $A$ is a predicate on valid resources, closed upwards under $incl$ between valid resources. Write $r ⊨ P$ when the predicate holds. Entailment is inclusion of predicates and mutual entailment gives equality. This last property will let us use agreement about a *description* to rewrite a *semantic* assertion.

The additive conjunction and disjunction are intersection and union. Universal and existential quantification are intersection and union over the index type. @fig-bi gives the other clauses. On the left $⊨$ takes the entire assertion to its right. Compare the two implications. Ordinary implication tests the consequent on an extension that already satisfies $P$. The wand lets the caller supply a separate resource for $P$.

Order makes weakening possible. If $r$ covers two components, it covers either of them, so $P sep Q tack.r P$. Thus this model is affine and $emp=tru$. A complete BI in the abstract development is an extensional complete order equipped with the intuitionistic and separating connectives and their laws. Affineness, persistence and the update operations are separate assumptions when a rule uses them.

The wand is right adjoint to separating conjunction,
$ P sep Q tack.r R quad "iff" quad P tack.r Q wand R. $
For the forward direction, an extension covering a resource for $P$ and one for $Q$ satisfies $R$. In the reverse direction, split a witness for $P sep Q$ and apply the wand at the first part to the second. Consequently separating conjunction preserves arbitrary joins in either argument. The core equation also gives $always P and Q tack.r always P sep Q$. If $r$ satisfies the left side, use $abs(r)$ and the original $r$ as the two parts. This is the precise reason we can keep a reusable fact alongside an unduplicated input.

The last clause in @fig-bi quantifies over the same frames as the update in @fig-ra. It is upward closed. If $r incl s$ and $s dot f$ is valid then $r dot f$ is valid too. The update at $r$ supplies the required result. This observation explains why taking an explicit upward closure in the implementation leaves the displayed semantics unchanged.

#lemma[Basic updates][
  We have $P tack.r upd P$, $upd (upd P) tack.r upd P$, and $upd P sep Q tack.r upd (P sep Q)$. Further, $a leadsto B$ implies
  $ Own(a) tack.r upd exists b in B. med Own(b). $
]
#proof Keep the input for introduction. For composition, present the very same frame to the second update. For framing, add the component satisfying $Q$ to the external frame before running the update and return it with the new component. For ownership, $a incl r$ ensures that every external frame compatible with $r$ is compatible with $a$. Choose the witness promised by the algebraic update. #qed

Arbitrary intersections and unions of upward-closed predicates are upward closed, so $A$ is complete. The same argument applies pointwise to families with any fixed domain. For a monotone endomap $F$ we use the Knaster–Tarski constructions @tarski
$ mu F = ⋀ \{X med bar.v med F(X) <= X\}, quad
  nu F = ⋁ \{X med bar.v med X <= F(X)\}. $
Here $<=$ is entailment, pointwise for families. If $m$ is the displayed meet then $F(m) <= F(X) <= X$ for every member of the set. Thus $F(m) <= m$. Monotonicity now makes $F(m)$ a member, giving $m <= F(m)$. The dual argument proves the second fixed-point equation. We will often use the reasoning principles directly,
$ F(X) <= X ==> mu F <= X, quad X <= F(X) ==> X <= nu F. $
No finitary approximation or continuity assumption enters these arguments.

== Predicates in context <indexed>

We use the function-space model of _Fibered Separation Logic_ @fsl[§§3–4]. For a context $Gamma$, use $A^Gamma$ for families of assertions, with pointwise order and connectives. A postcondition is the case $Gamma=Val$. For $f : Delta -> Gamma$, substitution $f^* P=P ∘ f$ has both adjoints. This is the adjoint interpretation of quantification @fo. Here the two operations take a join or a meet over each inverse image,
$ (exists_f X)(g) = ⋁_(f(d)=g) X(d), quad
  (forall_f X)(g) = ⋀_(f(d)=g) X(d). $
Thus $exists_f X <= Y$ iff $X <= f^* Y$, and $f^* Y <= X$ iff $Y <= forall_f X$. An empty inverse image gives bottom and top respectively. Projection gives ordinary binding. For example, a postcondition on $(g,v)$ can refer to parameters $g$ chosen before the procedure returned $v$.

This accounts for a useful property of recursive definitions. A change of variables through the syntax of a fixed point is justified by a condition on its *entire* recursive equation.

#prop[Substitution through a fixed point][
  Suppose $F$ and $G$ are monotone on $A^Gamma$ and $A^Delta$ respectively, and $f^* F(X)=G(f^* X)$ for all $X$. Then
  $ f^* (nu F)=nu G, quad f^* (mu F)=mu G. $
]
#proof Substitution takes a fixed point of $F$ to a fixed point of $G$, giving one inequality in each case. For the reverse greatest-point bound put $Y=nu G$. The unit $Y <= f^* exists_f Y$ gives
$ Y=G(Y) <= G(f^* exists_f Y) = f^* F(exists_f Y). $
By adjunction $exists_f Y$ is post-fixed for $F$. Apply coinduction and the adjunction once more. The least-point argument uses $f^* forall_f Y <= Y$ at $Y=mu G$ and induction. #qed

The commuting equation is a genuine premise. In @program a spawned thread receives a different mask and postcondition from its parent. Substitution that changes the parent alone must still account for this recursive call. Monotonicity by itself does not establish the equation.

== The representable fragment <representable>

Return to $A=iProp_Sigma$. A formula has a denotation by recursion on its tree. Pure leaves, additive conjunction and disjunction, separating conjunction, wand and the box are interpreted by the corresponding operations just defined. The binder clauses take the meet or join of the denotations of all children. For instance
$ den(c wand d) = den(c) wand den(d), quad
  den(forall n. med b(n)) = forall n. med den(b(n)). $

Two clauses refer to the resource model. Write $j$ for the inclusion of the user component into $R_Sigma$. Let $handle(iota,c)$ denote a persistent claim about a single entry of the registry, explained in @invariants. We use
$ den(atom(o,k)) &= Own(j(emit_(C_Sigma) (o,k))), \
  den(rawinv(ns,c)) &= exists iota in ns^arrow.t. med handle(iota,c). $
The atom consumes the actual *codes* of the children as arguments to $emit$. Likewise the second clause refers to an entry at code $c$. Looking up the entry and temporarily borrowing its contents will require a protocol. Structural interpretation alone gives no rule for taking $den(c)$ out of a handle.

An assertion $P$ is *exactly representable* if $den(c)=P$ for some $c$. This is a statement in the metalogic. To represent, for example, a natural-number existential, it suffices to have an exact representation of every instance. Choice gives a family of codes and the binder clause gives the desired equality. One may build formulas with arbitrary pure facts, but a pure fact tests no resource. It cannot in general implement a semantic predicate that inspects the current resource. There is no general operation for quoting arbitrary wands over semantic families, quantifiers over assertions or weakest preconditions. A particular such assertion can still be equivalent to a representable one.

== Storage with a supporting resource <storage>

#formal(<fig-storage>)[Converting an assertion, storing it and using its code. The code in #rule-name[pack] must support both the conversion and the first deposit.][
  *Two wands and a support*
  $ (P wandboth Q) eqdef (P wand Q) and (Q wand P) $
  $ store(P,H) $
  *Consequences*
  #named-rules(
    ("exact", $(store(P,emp)) quad "iff" quad exists c. med den(c)=P$),
    ("support", $store(always P,always P)$),
    ("pack", $store(P,H) quad quad H tack.r P$, $H tack.r exists c. med codec(P,c) sep den(c)$),
  )
]

Imagine having proved a reusable callback specification $always P$. A library wants to put $always P$ and a cell in an invariant. The cell has a code, but the callback might quantify over arbitrary postconditions. Does a table entry really have to describe the callback on every resource, including worlds where the provider never supplied this specification?

We can separate what goes into the table from what the creator retains. The table stores $c$. The public handle carries a reusable *conversion*. The first line of @fig-storage recalls the separating equivalence of Iris @ibi. Unlike $P both Q$, which states two entailments in the metalogic, $P wandboth Q$ is an assertion. A resource may supply both directions even when they fail at the unit. The box lets us reuse the conversion. Each application still requires its input. The second line asks for such a conversion under a support $H$. The existential is inside the entailment. The code may depend on which resource satisfies $H$. Once chosen for a particular object, it must work again every time that object is accessed.

#theorem[Empty support][
  The #rule-name[exact] equivalence in @fig-storage specializes to a claim about validity in the resource model.
  $ (tack.r exists c. med codec(P,c)) quad "iff" quad exists c. med den(c)=P. $
]
#proof Evaluate the entailment at the valid unit. This yields *one* code $c$ and a conversion holding at the unit. Every resource extends the unit, so the conversion holds everywhere. Remove the box and supply an arbitrary resource satisfying $P$ to the first wand at the unit. This proves $P tack.r den(c)$. The other wand proves the converse. Extensionality gives equality. In the reverse direction choose the given code. Both directions become identity wands, valid already at the core of every resource. #qed

The #rule-name[support] rule in @fig-storage explains why the callback can be arbitrary. Choose the pure code for truth. The forward conversion forgets the boxed specification. The reverse conversion uses the specification retained persistently from the support. When $P$ is a linear permission, attempting the same construction for $store(P,P)$ would require producing $P$ from truth using only its core. For an exclusive cell that core contains no cell.

#lemma[Packing an initial value][
  If $store(P,H)$ and $H tack.r P$, one copy of the support suffices for both the conversion and the deposit.
  $ H tack.r exists c. med codec(P,c) sep den(c). $
]
#proof At a resource satisfying $H$ we have both $P$ and a witness $c$ for the conversion. This is initially an additive conjunction. Separate off the boxed conversion using the core equation of @assertions, keep a copy and apply the forward wand to $P$. This leaves precisely the conversion and the table contents. #qed

The two premises are independent. The first describes how to move back and forth. The second pays for the first deposit. A linear $P$ with an exact code satisfies both with $H=P$. Nothing in the proof duplicates $H$.

*Composition.* With a common support, conversions for $P$ and $Q$ combine under $sep$, $and$, $or$ and $wand$. To encode $P wand Q$, take an input for the code of $P$, run the conversion *backwards* to supply the original wand, then encode its output. The reverse conversion uses the opposite two directions. For $P sep Q$ one may also combine a support for $P$ with a separate support for $Q$ using $sep$. In the callback example this permits a table row for the cell and truth, with a public conversion retaining the callback.

For natural-number binders one sufficient premise is $store(P(n),H)$ for every $n$. At the given resource, choose the entire family of codes. Their persistent conversions hold at the same core. Both quantifiers can now be converted in either direction. If each instance instead needs $H(n)$, then $forall n. med H(n)$ suffices. Merely possessing $exists n. med H(n)$ generally equips us for one index. A client who changes a counter from $7$ to $8$ must eventually be able to close at $8$, even if it was allocated at $7$.

== Naming propositions <receipts>

A receipt serves a different purpose from a conversion. Two clients meeting at the same name need an equality they can use in *any* surrounding assertion. If each had a conversion valid only with its private support, equality of the physical codes alone would not imply that conclusion.

For each assertion $P$, choose a representative $c_P$ when one exists. Use an arbitrary fallback, say the code of false, otherwise. The definition checks the choice explicitly. In the agreement bank for a single proposition, suppressing the singleton function argument, we obtain
$ (gamma saved P) eqdef pure(den(c_P)=P) and ghost(ag(c_P),gamma). $
The pure conjunct ensures that a fallback confers no rights. The receipt itself has an exact code, consisting of the pure check and an atom. It is persistent because $ag(c_P)$ is its own core.

#prop[Saved propositions][
  From $tack.r exists c. med codec(P,c)$ one obtains $tack.r upd exists gamma. med gamma saved P$. For every $gamma$,
  $ (gamma saved P) sep (gamma saved Q) tack.r pure(P=Q). $
]
#proof The empty-support theorem justifies the chosen code. Allocate a fresh singleton agreement entry by @banks. For agreement, validity at a shared name yields $c_P=c_Q$. Apply denotation and use the two pure conjuncts. #qed

The generalization to an $I$-indexed predicate saves an element of $Agree(I -> C_Sigma)$ and requires exactness at each index. Equality of functions yields pointwise equality of the represented family. In particular the slot's provider can derive exactness from a receipt and install the full row. Later the worker rewrites the input from its grant using the equation above. The grant contains the actual resource, which agreement alone could never supply.
