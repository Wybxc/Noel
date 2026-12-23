#import "layout.typ": *
#import "symbols.typ": *

= Assertions and their representations <base>

The creator of a lock has one private cell and a reusable contract. It must establish the initial state of the invariant and equip every future client to recover the promised assertion. The registry and the handle can supply different parts of that promise.

== Interpreting assertions on resources <assertions>

Fix a resource algebra $M$. Write $A=asrt(M)$ for the upward-closed predicates on valid resources and $r ⊨ P$ when $P$ holds at $r$. Entailment is inclusion, so mutual entailment gives equality of assertions.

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

In the logic of bunched implications (BI) @bi, $P and Q$ tests both conjuncts on the entire resource. To establish $P sep Q$ we split out compatible parts whose product lies below it. Upward closure allows us to discard either part, so $P sep Q tack.r P$ and $emp$ holds everywhere. This *affineness* lets us forget, for example, the grant returned by a child thread. Ownership alone consequently imposes no obligation to free the cell on exit.

In @fig-bi, $⊨$ binds the whole assertion on its right. Ordinary implication tests extensions of the current resource. The wand accepts a separate resource from its caller, giving the adjunction
$ P sep Q tack.r R quad "iff" quad P tack.r Q wand R. $
Thus separating conjunction preserves arbitrary joins in either argument.

For the lock we need to go in the other direction, starting with two facts about *one* resource and producing a separating conjunction. If $r ⊨ always P and Q$, idempotence of the core gives $abs(r) ⊨ always P$. Since $abs(r) dot r=r$, the whole of $r$ remains available for $Q$. Thus
$ always P and Q tack.r always P sep Q. $
The box is essential. If both conjuncts were full ownership of the same cell, the left side would need one cell and the right side two full shares.

The basic update of @fig-bi quantifies over the same frames as @fig-ra.

#lemma[Basic updates][
  We have $P tack.r upd P$, $upd (upd P) tack.r upd P$, and $upd P sep Q tack.r upd (P sep Q)$. Further, $a leadsto B$ implies
  $ Own(a) tack.r upd exists b in B. med Own(b). $
]

#proof For the frame law, add the retained resource to the external frame before invoking the update. This forces the result to remain compatible with it. @ordinary gives the details and the other standard calculations. #qed

*Fixed points.* Arbitrary intersections and unions interpret quantification and make $A$ a complete lattice. Families $A^Gamma$ inherit the order and BI operations pointwise (@indexed). Write $<=$ for entailment in a complete BI or pointwise between families. For a monotone endomap $F$, Knaster–Tarski @tarski gives
$ mu F = ⋀ \{X med bar.v med F(X) <= X\}, quad
  nu F = ⋁ \{X med bar.v med X <= F(X)\}, $
together with the principles of induction and coinduction,
$ F(X) <= X ==> mu F <= X, quad X <= F(X) ==> X <= nu F. $
Neither principle requires continuity or a bound on the number of iterations.

== Denotation and exact representability <representable>

For the resource algebra $R_Sigma$ of @fig-codes, the semantic assertion space is $iProp_Sigma$. Stored formulas are interpreted in $iProp_Sigma$ by recursion on their tree structure. Pure leaves, conjunction, disjunction, separating conjunction, the wand, and the box take their semantic meanings from @fig-bi. A binder takes the meet or join over the denotations of its children, as in
$ den(c wand d) = den(c) wand den(d), quad
  den(forall n. med b(n)) = forall n. med den(b(n)). $
Two constructors behave differently. Let $j$ include the user component in $R_Sigma$, and write $handle(iota,c)$ for the persistent claim that the invariant registry maps name $iota$ to code $c$. Then
$ den(atom(o,k)) &= Own(j(emit_(C_Sigma) (o,k))), \
  den(rawinv(ns,c)) &= exists iota in ns^arrow.t. med handle(iota,c). $
These two clauses use the child *codes* directly. A claim about a registry entry tells us which formula to interpret on opening. It confers no ownership of the resources satisfying that formula.

An assertion $P$ is *exactly representable* when $den(c)=P$ for some formula $c$. The equality holds on every valid resource. A pure leaf can contain any mathematical proposition, but its truth cannot depend on the current resource. The grammar has no general constructor for a weakest precondition or for quantification over assertions. A particular assertion of either form may still have a representation.

== Representability relative to a supporting assertion <storage>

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

Let the lock promise $d mapsto v sep always Q$. We have a formula for the cell. The contract $Q$ may quantify over arbitrary postconditions, well beyond the binders in @fig-codes. Yet the thread installing the lock already has $always Q$. It can arrange for each client to obtain the contract from the handle and the cell from the invariant. On closing, the client returns the cell and a copy of the contract. It can keep the contract for its own use as well.

The stored formula alone need not describe everything the invariant protects. To say how it works together with the handle, we use the separating equivalence of Iris @ibi,
$ (P wandboth Q) eqdef (P wand Q) and (Q wand P). $
Mutual entailment $P both Q$ is a statement about all resources. A separating equivalence is itself an assertion. It can hold because a particular resource supplies extra evidence. Boxing the pair of wands lets a client reuse it, though each application still needs an input.

An assertion $P$ is *representable under support $H$* when
$ store(P,H). $
Because the existential sits inside the entailment, different resources satisfying $H$ may choose different codes $c$. Once an invariant is installed, its code is fixed, so the boxed conversion must work with that same $c$ on every future opening.

In the lock example, #rule-name[support] represents $always Q$ by the formula for truth. The forward wand can discard $always Q$, and the backward wand recovers it from the handle. The same trick would fail for the cell. The core of a resource with exclusive ownership retains no such ownership.

At installation we need both a conversion and an initial body. Asking the creator for $H sep H$ would make installation impossible whenever $H$ includes the full cell.

#lemma[Packing the initial body][
  If $store(P,H)$ and $H tack.r P$, then
  $ H tack.r exists c. med codec(P,c) sep den(c). $
]

#proof Fix a resource satisfying $H$. The two hypotheses give both $P$ and a code $c$ with a persistent conversion, initially in additive conjunction because both come from the same resource. The core law $always A and B tack.r always A sep B$ of @assertions separates the boxed conversion from $P$. We keep one copy of the conversion and apply its forward wand to $P$, obtaining $den(c)$ as the initial body. #qed

For example, we can take $H=P=d mapsto v sep always Q$. Only the conversion is copied.

*Composing representations.* With common support $H$, we can combine codes for $P$ and $Q$ using $sep$, $and$, $or$ or $wand$. For separating conjunction we can also combine two supports as $H_1 sep H_2$. This justifies the lock construction from the separate representations of the cell and the contract.

The interesting case is the wand. Given $P wand Q$ and a fresh argument satisfying $den(c)$, use the backward conversion to obtain $P$, apply the wand to get $Q$, then use the forward conversion to obtain $den(d)$. This yields $den(c) wand den(d)$. Reversing both conversions proves the other direction.

For a natural-number binder, assume $store(P(n),H)$ for each $n$. At any resource satisfying $H$ we choose a code for each index. All the conversions hold at the same core, so we can convert in either direction for both universal and existential quantifiers. When each index has its own support $H(n)$, universal support $forall n. med H(n)$ is sufficient for both binders. The weaker premise $exists n. med H(n)$ supplies only one conversion. Even for an existential body, the witness on closing may differ from the one on opening. A client that increments a counter from $7$ to $8$ must be able to close the invariant at $8$ as well.

*Representation without supporting resources.* At first sight, $store(P,emp)$ still permits a different code at every resource. The valid unit removes that freedom.

#theorem[Empty support][
  In the model of upward-closed predicates on valid resources, an assertion has a representation with empty support if and only if it has an exact representation.
  $ (tack.r exists c. med codec(P,c)) quad "iff" quad exists c. med den(c)=P. $
]

#proof Evaluating the entailment at the valid unit $eps$ yields a code $c$ whose boxed conversion holds at $eps$. Every valid resource extends $eps$, so the same conversion holds everywhere, and eliminating the box gives both wands at $eps$. For any valid resource $r$ satisfying $P$, the identity $eps dot r = r$ lets us pass $r$ to the forward wand to obtain $r ⊨ den(c)$. The backward wand yields the reverse inclusion, and extensionality gives $den(c) = P$. Conversely, if $den(c) = P$, both wands are identities that hold at every core, requiring no support. #qed

== Exact representation and saved propositions <receipts>

Two different contracts $always Q_1$ and $always Q_2$, each supported by itself, can use the same formula for truth. Agreement on that formula would tell the worker nothing about the equality of the contracts. For saved propositions we therefore require exact representations.

Specializing the indexed construction of @arities to a singleton yields the receipt
$ (gamma saved P) eqdef pure(den(c_P)=P) and ghost(ag(c_P),gamma), $
where $c_P$ is the chosen code for $P$ when one exists and the formula for false otherwise. Because $ag(c_P)$ is its own core, the receipt is persistent. It is also exactly representable, since its formula conjoins a pure leaf with an ownership atom.

#prop[Saved propositions][
  Suppose the signature contains a bank for saved propositions. From $tack.r exists c. med codec(P,c)$ we obtain $tack.r upd exists gamma. med gamma saved P$. At any name $gamma$,
  $ (gamma saved P) sep (gamma saved Q) tack.r pure(P=Q). $
]

#proof By the empty-support theorem, $store(P,emp)$ supplies a code denoting $P$, so $den(c_P) = P$. Fresh allocation as in @banks yields ownership of $ghost(ag(c_P),gamma)$, and exactness supplies the pure equality conjunct. For agreement, validity of two fragments at $gamma$ forces $c_P = c_Q$, and combining that equality with both pure checks gives $P = Q$. #qed

For an indexed predicate the same argument uses one element of $Agree(I -> C_Sigma)$ and identifies the whole family.

*Hiding the witness.* In @fig-worker the producer installs the slot for a fixed precondition $P$ and then hides the choice *outside* the invariant. The receipt's pure check gives the installer a formula for $P$, even when the installer knows nothing else about it. The concrete producer in @race already has such a formula for $d mapsto v$. Neither proof has to encode the callback contract.

Moving that existential changes the representation proof. Write the occupied branch as
$ R(P) eqdef a mapsto f sep (gamma saved P) sep P. $
Place $exists P. med R(P)$ *inside* the invariant, alongside the alternative $a mapsto unit$. A formula for one particular $P_0$ does not by itself explain how to represent this existential. But the producer also holds a receipt for $P_0$. Under that support we have
$ always (gamma saved P_0) tack.r always ((exists P. med R(P)) wandboth R(P_0)). $
For the forward wand, unpack the occupied branch. It gives us $R(P)$ for some $P$, including a second receipt. Agreement with the producer's receipt forces $P=P_0$, so we have $R(P_0)$. For the reverse wand, simply choose $P_0$ as the witness. The only evidence we kept in reserve was the persistent receipt. Both directions therefore hold under the box.

The receipt certifies an exact code for $P_0$. Together with codes for $a mapsto f$ and $gamma saved P_0$ this gives one for $R(P_0)$. Under the receipt, the same code now represents the existential. Adding the empty branch represents the whole body. Installation still requires the resources in $R(P_0)$.

The receipt lets us eliminate a particular existential over assertions without extending the grammar. There is no appeal to a general law for moving quantifiers through invariants. @checking gives the Lean proof.
