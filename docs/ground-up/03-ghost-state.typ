#import "layout.typ": *
#import "symbols.typ": *

= Ghost state and the limits of agreement <resources>

In the worker proof, receipts behaved very differently from full ownership of the private cell. A producer could keep one copy of a receipt while placing another in the slot, and when the two copies met they immediately identified the saved assertion. Two full permissions for the same cell, on the other hand, cannot coexist.

A first attempt at implementing receipts might store the assertion $P$ itself in ghost state under a fresh name $gamma$. Even the size of the resulting model is problematic. We want the assertion space to contain all upward-closed predicates on valid resources. If each assertion also gave rise to a singleton resource, no two of them comparable under extension, this space would contain a copy of its own power set.

There is a second difficulty, which we can see without committing to any particular model. Suppose we allow the assertion we save to depend on the fresh name we choose for it. With persistent receipts and immediate agreement, that freedom alone leads to a contradiction. To see how the contradiction arises, we first need a precise account of how ghost resources compose and how a fresh name is allocated.

== Resource algebras for ownership and agreement <algebras>

We follow the presentation of resource algebras in Iris @iris[§3], specializing to discrete algebras with a unit. A separation algebra @la expresses compatibility by making composition partial. Here we can always form the product $a dot b$ of two elements and rearrange its factors, while a separate validity predicate $Valid$ records whether a product describes a possible state.

The underlying structure is a commutative monoid $(M,dot,eps)$ whose unit $eps$ is valid. We say that $b$ *extends* $a$ when $b$ contains $a$ as a factor, written $a incl b$, and validity passes down to every factor. Alongside composition, the algebra provides a total operation $a mapsto abs(a)$, the *core*, which extracts the shareable part of a resource. The laws in @fig-ra already force $abs(a)$ to be duplicable. Applying the first core equation to $abs(a)$ and simplifying with the second yields $abs(a) dot abs(a)=abs(a)$.

A thread holding $a$ can change it without knowing what other threads own only if the change stays compatible with every resource those threads might hold. We write $a leadsto B$ for a *frame-preserving update* to a target set $B$, meaning that for every frame $f$ compatible with $a$, some replacement $b in B$ is compatible with that same $f$. When $B$ is a singleton we write $a leadsto b$. The choice of $b$ may depend on $f$. We will use precisely this freedom when allocating a fresh name.

#formal(<fig-ra>)[Axioms of a discrete unital resource algebra, where the update target $B$ is a subset of $M$.][
  *Extension and validity*
  $ a incl b quad "iff" quad exists c. med b=a dot c $
  $ Valid(eps) quad quad Valid(a dot b) ==> Valid(a) $
  *Core*
  $ abs(a) dot a = a quad quad abs(abs(a))=abs(a) quad quad a incl b ==> abs(a) incl abs(b) $
  *Frame-preserving update*
  $ a leadsto B quad "iff" quad
    forall f. med Valid(a dot f) ==> exists b in B. med Valid(b dot f) $
]

*Exclusive ownership.* The algebra $Ex(X)$ isolates the simplest pattern of exclusivity. Its elements are a unit, an element $ex(x)$ for each $x in X$, and an invalid element representing conflict. Any two nonunits compose to a conflict, even two copies of $ex(x)$, and every core is the unit. Because the only frame compatible with $ex(x)$ is the unit, its owner may change the value freely, giving $ex(x) leadsto ex(y)$. Full ownership of a heap cell has a similar exclusion property, although the heap algebra of @heap also lets us split a full permission into fractional shares.

*Agreement.* Free duplication of receipts has a consequence for updates. In $Agree(X)$ the elements are subsets of $X$, composition is union, the unit is the empty set, and the core is the identity. A set is valid when it has at most one member. Writing $ag(x)$ for a singleton, we obtain
$ ag(x) dot ag(x) = ag(x), quad
  Valid(ag(x) dot ag(y)) ==> x=y. $
The first equation lets the producer hand a copy of a receipt to each party. The implication tells the two parties that their payloads must match when they meet. Together they rule out $ag(x) leadsto ag(y)$ for $x != y$, since another copy of $ag(x)$ is a compatible frame before the change and an incompatible one afterward.

*Products and finite maps.* A proof often combines several kinds of ghost state, with many independently named instances of each. In a product, all operations and validity act componentwise. In a finite partial map $K fmap M$, absence acts as the unit at each key, overlapping entries combine with the operation of $M$, and the core preserves the domain while taking the core of each payload. One convenient implementation admits maps of arbitrary support as elements and imposes finite support as part of validity. Because the domain of a product is the union of the two domains, every factor of a valid map still has finite support.

*Authority and fragments.* Sometimes local claims must stay synchronized with a single global state. For that we pair an exclusive authority $auth a$ with fragments $frag b$ that compose according to a monoid. The standard inclusion construction requires $Valid(a)$ and $b incl a$ when an authority is present, and $Valid(b)$ when it is absent, while two authorities always conflict. The heap in @heap uses a variant of this construction, where the authority fixes the contents of each cell and the fragments also bound the shares held by its readers.

== Allocating named resources <banks>

The slot and an unrelated library might both rely on agreement over the same type of values, and neither should interfere with the other's names. To keep their namespaces separate, we assign each role $i$ its own component, called a *bank*, inside a finite product @iris[§3.2]. If the payload algebra for role $i$ is $M_i$, the global resource lives in
$ U = product_i (NN fmap M_i). $
A name $gamma$ picks a natural number in the bank for its role. We write $ghost(a,gamma)$ for ownership of the singleton map at $gamma$ in that bank, with the unit in every other bank.

Notice that an absent entry differs from an entry holding $eps$, even though $eps$ carries no payload information. Once a key is allocated, it remains in the domain of the core, whereas no factor of an empty map can contain that key. Creating a fresh name therefore requires an update.

#lemma[Allocation][
  Suppose $g(gamma)$ is a valid payload for every name $gamma$ of a given role. The unit admits a frame-preserving update to the set of singleton maps $[gamma arrow.l g(gamma)]$ in the corresponding bank.
]
#proof Fix a compatible global frame. Its projection onto the selected bank has finite domain, so there is a natural number outside that domain. At that fresh name the new entry is valid by hypothesis. All other entries and all other banks remain unchanged, and adding a single entry preserves finite support. This choice of name therefore works for the given frame. #qed

In the logic, this lemma justifies $tack.r upd exists gamma. med ghost(g(gamma),gamma)$, where $upd$ is the basic update modality. Because the target is a set of singleton maps, the payload $g(gamma)$ may depend on the fresh name $gamma$ chosen by the update. For ordinary data this freedom is convenient. We will see why it becomes problematic when we try to allocate arbitrary assertions with immediate agreement.

== Two obstructions to unrestricted saved propositions <paradox>

The natural choice for a bank of receipts would be an agreement algebra $Agree(A)$ over the space $A$ of assertions. Let us try to build that space.

*The size of the assertion space.* Write $asrt(M)$ for the upward-closed predicates on valid elements of $M$. Suppose we could solve $A=asrt(M(A))$, where the resource algebra $M(A)$ has an independent agreement component for arbitrary members of $A$. Fix a name and let $r_P$ be the valid resource containing only $ag(P)$ at that name. For each subset $D subset.eq A$, define
$ T_D(r) quad "iff" quad exists P in D. med r_P incl r. $
This predicate is upward closed, hence an element of $A$. Yet the singletons satisfy $r_P incl r_Q$ only when $P=Q$, so
$ T_D(r_Q) quad "iff" quad Q in D. $
We could recover every subset $D$ from its predicate $T_D$, yielding an injection from the power set of $A$ into $A$ in violation of Cantor's theorem.

The argument relies on two hypotheses. First, the predicate space is rich enough to admit $T_D$ for every subset $D subset.eq A$. Second, each singleton $r_P$ can be observed independently. Restricting the predicates, changing the observations, or storing elements of a smaller domain changes the problem. A fixed-point theorem for monotone maps on a complete lattice would already require a lattice on which to act. Here we are still trying to construct the underlying set $A$.

*The named-proposition paradox.* Changing the model would still leave a conflict between three rules of the proposed interface @iris[§3.3]. Suppose receipts are persistent, they give immediate agreement, and the allocation rule lets us save any assertion that depends on the fresh name. Consider
$ L(gamma) &eqdef exists P. med (gamma saved P) sep always(P => fls), \
  D(gamma) &eqdef (gamma saved L(gamma)). $
In the presence of $D(gamma)$, assuming $L(gamma)$ supplies a receipt for some $P$ together with a persistent refutation of $P$. Immediate agreement identifies this $P$ with $L(gamma)$, contradicting the assumption. Because $D(gamma)$ is persistent, this establishes
$ D(gamma) tack.r always(L(gamma) => fls). $
Now choose $P=L(gamma)$ as the witness in the definition of $L(gamma)$. The receipt $D(gamma)$ and the refutation just derived supply both conjuncts. Thus $D(gamma)$ entails both $L(gamma)$ and its refutation, yet unrestricted name-dependent allocation could create just such a receipt.

Iris breaks this cycle by guarding the agreement conclusion with a later modality @iris2[§4.3]. In the worker proof, however, we used the equality immediately to turn the grant into the required precondition. We will keep immediate agreement by restricting which assertions can be named. In place of $Agree(A)$ we will use agreement on a fixed set of formulas chosen before we define the assertions. The question is how to state that restriction so that a library can establish it for its own resources.
