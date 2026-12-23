#import "layout.typ": *
#import "symbols.typ": *

= Ghost state and the limits of agreement <resources>

A producer can keep a copy of a receipt while putting another copy in the slot. Doing the same with full ownership of the private cell would invalidate the worker proof. To explain this difference, we need to say which resources can coexist and what their owners may change.

== Resource algebras for ownership and agreement <algebras>

We follow the presentation of resource algebras in Iris @iris[§3], specializing to discrete algebras with a unit. A separation algebra @la expresses compatibility by making composition partial. Here we can always form a product $a dot b$ and rearrange its factors. A separate validity predicate $Valid$ tells us whether the product describes a possible state.

The underlying structure is a commutative monoid $(M,dot,eps)$. We say that $b$ *extends* $a$ if it contains $a$ as a factor, written $a incl b$. Validity is inherited by factors. Besides composition, the algebra has a total operation $a mapsto abs(a)$, the *core*, which extracts the information that can be shared. The laws in @fig-ra imply that $abs(a)$ can be duplicated. Indeed, applying the first core equation to $abs(a)$ and using the second gives $abs(a) dot abs(a)=abs(a)$.

A thread that owns $a$ can change it without knowing what other threads own only if the change respects their resources. We write $a leadsto B$ for a *frame-preserving update*. For every frame $f$ compatible with $a$, some replacement $b in B$ must be compatible with the same $f$. We write $a leadsto b$ for a singleton target. Allowing the choice of $b$ to depend on $f$ will be important when allocating a fresh name.

*Exclusive ownership.* The algebra $Ex(X)$ has a unit, an element $ex(x)$ for each $x in X$, and an invalid element representing conflict. Any two nonunits compose to a conflict, even if they are copies of $ex(x)$. Every core is the unit. Since the only frame compatible with $ex(x)$ is the unit, the owner may change the value freely, giving $ex(x) leadsto ex(y)$.

*Agreement.* In $Agree(X)$ the elements are subsets of $X$. Composition is union, the unit is the empty set and the core is the identity. A set is valid if it has at most one member. Writing $ag(x)$ for a singleton, we obtain
$ ag(x) dot ag(x) = ag(x), quad
  Valid(ag(x) dot ag(y)) ==> x=y. $
The first equation lets the producer give a receipt to each party. The second tells them what they can conclude when they meet. Together they rule out $ag(x) leadsto ag(y)$ for $x != y$, since another copy of $ag(x)$ would be a compatible frame before the change and an incompatible one afterwards.

#formal(<fig-ra>)[Discrete unital resource algebras. The target $B$ is a subset of $M$.][
  *Extension and validity*
  $ a incl b quad "iff" quad exists c. med b=a dot c $
  $ Valid(eps) quad quad Valid(a dot b) ==> Valid(a) $
  *Core*
  $ abs(a) dot a = a quad quad abs(abs(a))=abs(a) quad quad a incl b ==> abs(a) incl abs(b) $
  *Frame-preserving update*
  $ a leadsto B quad "iff" quad
    forall f. med Valid(a dot f) ==> exists b in B. med Valid(b dot f) $
]

*Products and finite maps.* In a product all operations and validity act componentwise. In a finite partial map $K fmap M$, absence serves as the unit at each key and we combine overlapping entries with the operation of $M$. Taking the core preserves the domain and takes the core of each payload. One implementation admits maps of arbitrary support as elements and requires finite support for validity. Since the domain of a product is the union of the two domains, every factor of a valid map still has finite support.

*Authority and fragments.* To constrain local claims by a global fact, we combine an exclusive authority $auth a$ with fragments $frag b$ that compose according to a monoid. The standard inclusion construction requires $Valid(a)$ and $b incl a$ in the presence of an authority, and $Valid(b)$ in its absence. Two authorities always conflict. The heap in @heap uses a variant of this construction. There the authority determines the contents of each cell, while the fragments also bound the shares of a cell held by its readers.

== Allocating named resources <banks>

The slot and an unrelated library might both use agreement on the same type of values. To allocate their names independently, we give each role $i$ a component, called a *bank*, in a finite product @iris[§3.2]. If the payload algebra of that role is $M_i$, the global resource has type
$ U = product_i (NN fmap M_i). $
A name $gamma$ selects a natural number in the bank for its role. We write $ghost(a,gamma)$ for ownership of the singleton map at that name, with the unit in every other bank.

The difference between an absent entry and an entry containing $eps$ matters even when the payload carries no information. An allocated entry survives in the core, whereas no factor of an empty map can contain that entry. To create a new name we need an update.

#lemma[Allocation][
  Suppose $g(gamma)$ is a valid payload for every name $gamma$ of a given role. The unit admits a frame-preserving update to the set of singleton maps $[gamma arrow.l g(gamma)]$ in the corresponding bank.
]
#proof Fix a compatible global frame. Its projection onto the selected bank has finite domain, so there is a natural number outside that domain. At the fresh name the new entry is valid by hypothesis. All other entries and all other banks are unchanged, and adding a single entry preserves finite support. This choice of name therefore works for the given frame. #qed

In the logic this gives $tack.r upd exists gamma. med ghost(g(gamma),gamma)$, where $upd$ is the basic update modality. The lemma permits the payload to depend on the name chosen by the update. For ordinary data this freedom is convenient. For assertions it raises a difficulty.

== Two obstructions to unrestricted saved propositions <paradox>

To implement a receipt for $P$, the obvious choice is an agreement bank whose payload is $P$ itself. Taking $A$ to be the space of assertions, this would give the bank algebra $Agree(A)$. We first examine whether the resulting space of resources can be defined, and then ask what would follow from the proposed interface alone.

*The size of the assertion space.* Write $asrt(M)$ for the upward-closed predicates on valid elements of $M$. Suppose that a set $A=asrt(M(A))$ exists, with an independent agreement component for arbitrary members of $A$. Fix a name and let $r_P$ be the valid resource containing just $ag(P)$ at that name. For each subset $D subset.eq A$ define
$ T_D(r) quad "iff" quad exists P in D. med r_P incl r. $
This predicate is upward closed, hence an element of $A$. But the singletons satisfy $r_P incl r_Q$ only when $P=Q$, so
$ T_D(r_Q) quad "iff" quad Q in D. $
We could recover every subset $D$ from its predicate $T_D$, giving an injection of the power set of $A$ into $A$ in violation of Cantor's theorem.

The argument uses both the full space of upward-closed predicates and the ability to observe each singleton independently. Restricting the predicates, changing the observations or storing elements of a smaller domain changes the problem. A fixed-point theorem for monotone operations would already require a complete lattice on which to act. Here it is the underlying set that we are trying to construct.

*The named-proposition paradox.* Even without choosing a model, we can see a conflict between three proposed rules @iris[§3.3]. Suppose that receipts are persistent, that they give immediate agreement, and that the allocation rule above lets us save any assertion depending on the fresh name. Consider
$ L(gamma) &eqdef exists P. med (gamma saved P) sep always(P => fls), \
  D(gamma) &eqdef (gamma saved L(gamma)). $
In the presence of $D(gamma)$, an assumption of $L(gamma)$ supplies a receipt for some $P$ and a persistent refutation of $P$. Agreement identifies this $P$ with $L(gamma)$, contradicting the assumption. Since $D(gamma)$ is persistent, this establishes
$ D(gamma) tack.r always(L(gamma) => fls). $
Now take $P=L(gamma)$ as the witness in the definition of $L(gamma)$. The receipt $D(gamma)$ and the refutation just derived supply both conjuncts. Thus $D(gamma)$ entails $L(gamma)$ as well as its refutation, yet unrestricted allocation could create just such a receipt.

Iris guards the agreement conclusion with a later modality @iris2[§4.3]. In the worker proof we used the equality immediately, to turn the grant into the required precondition. To retain that rule we will restrict which assertions can be named. The question is how to state the restriction so that a library can establish it for its own resources.
