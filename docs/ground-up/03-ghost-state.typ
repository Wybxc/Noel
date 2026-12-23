#import "layout.typ": *
#import "symbols.typ": *

= Ghost state and the limits of agreement <resources>

Agreement makes a receipt safe to copy, at the cost of fixing its payload. Even if no one has yet made a copy, an update must respect a frame in which someone has. For ordinary data this works well. For assertions, two different problems arise. One concerns the size of the model. The other concerns what we may let a client do when allocating a fresh name.

== Resource algebras for ownership and agreement <algebras>

We use discrete resource algebras with a unit, following Iris @iris[§3]. A separation algebra @la can express conflict by making composition partial. Here $a dot b$ is always defined. A separate predicate $Valid$ on the commutative monoid $(M,dot,eps)$ tells us which products describe possible states. We write $a incl b$ when $b$ extends $a$. The *core* $abs(a)$ extracts the shareable part of $a$. Its duplicability, $abs(a) dot abs(a)=abs(a)$, follows from @fig-ra.

An update may change a resource while others retain compatible fragments. Formally, a *frame-preserving update* $a leadsto B$ to a target set $B$ requires that for every frame $f$ with $Valid(a dot f)$, some $b in B$ satisfies $Valid(b dot f)$. We write $a leadsto b$ for a singleton target. Because the existential sits inside the universal, $b$ may depend on $f$.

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

*Agreement.* The elements of $Agree(X)$ are subsets of $X$. We compose them by union, with the empty set as unit and the identity as core. A set is valid if it has at most one member. Writing $ag(x)$ for a singleton yields
$ ag(x) dot ag(x) = ag(x), quad
  Valid(ag(x) dot ag(y)) ==> x=y. $
The producer can give each party a copy. When the parties meet, validity forces the payloads to match. For $x != y$ this rules out $ag(x) leadsto ag(y)$. Another copy of $ag(x)$ is a compatible frame before the change and conflicts afterward.

An element $ex(x)$ in the exclusive algebra has only the unit as a compatible frame, so its owner may replace it freely. The heap in @heap combines an exclusive authority over the contents with fragments that readers can split into shares. @ordinary gives the standard constructions.

== Allocating named resources <banks>

Two libraries can use the same payload type without sharing names. Give each role $i$ a separate *bank* of named resources in a finite product @iris[§3.2],
$ U = product_i (NN fmap M_i), $
with payload algebra $M_i$. We combine resources pointwise, taking the product of payloads at overlapping names. A valid bank has finite domain. In a given bank, $ghost(a,gamma)$ denotes ownership of the singleton map sending $gamma in NN$ to $a$, with all other banks empty.

Even a key holding $eps$ appears in the core. No factor of the empty map contains such a key, so fresh allocation needs an update.

#lemma[Allocation][
  Suppose $g(gamma)$ is a valid payload for every name $gamma$ of a given role. The unit admits a frame-preserving update to the set of singleton maps $[gamma arrow.l g(gamma)]$ in the corresponding bank.
]
#proof Any compatible global frame projects to a valid map in the target bank with finite domain, leaving a natural number $gamma$ outside it. Placing the valid entry $g(gamma)$ at $gamma$ leaves other entries and banks untouched and adds one key, preserving validity and finite support. #qed

In the logic, this lemma justifies $tack.r upd exists gamma. med ghost(g(gamma),gamma)$, where $upd$ is the basic update modality. The update chooses the name after it sees the frame. The payload $g(gamma)$ can in turn depend on that name.

== Two obstructions to unrestricted saved propositions <paradox>

A natural implementation of a receipt for $P$ would put $ag(P)$ in an agreement bank over the assertion space $A$.

*The size of the assertion space.* Write $asrt(M)$ for upward-closed predicates on valid elements of $M$, and suppose $A=asrt(M(A))$ where $M(A)$ has an independent agreement component over $A$. Fix a name and let $r_P$ be the valid singleton holding only $ag(P)$ there. For each $D subset.eq A$, define
$ T_D (r) quad "iff" quad exists P in D. med r_P incl r. $
Each $T_D$ is upward closed and lies in $A$. Because the singletons are incomparable under extension, with $r_P incl r_Q$ only when $P=Q$, we obtain
$ T_D (r_Q) quad "iff" quad Q in D. $
Recovering $D$ from $T_D$ injects the power set of $A$ into $A$, violating Cantor's theorem. The argument needs every $T_D$ to be an assertion and each $r_P$ to be separately observable. A lattice fixed-point theorem presupposes an ordered set on which to work. Here the very existence of that set is at stake.

*The named-proposition paradox.* Even a revised model cannot combine persistent receipts, immediate agreement, and name-dependent allocation of arbitrary assertions @iris[§3.3]. Define
$ L(gamma) &eqdef exists P. med (gamma saved P) sep always(P => fls), \
  D(gamma) &eqdef (gamma saved L(gamma)). $
Name-dependent allocation would let us save $L(gamma)$ at the fresh name $gamma$, producing $D(gamma)$. If $L(gamma)$ also held, it would supply a receipt for some $P$ and a persistent refutation of $P$. We can set aside a copy of $D(gamma)$ to compare the receipts, since $D(gamma)$ is persistent. Agreement forces $P=L(gamma)$, contradicting the refutation. Persistence of $D(gamma)$ yields
$ D(gamma) tack.r always(L(gamma) => fls). $
Conversely, choose $P=L(gamma)$ in the definition of $L(gamma)$. One copy of $D(gamma)$ supplies the receipt, another the persistent refutation. Hence $D(gamma)$ entails $L(gamma)$ and its refutation. A sound update cannot produce such a resource.

Iris 2.0 delays agreement @iris2[§4.3]. To keep agreement immediate, we restrict the rule for saving propositions while retaining general name-dependent resource allocation. We choose $P$ before the fresh name $gamma$, ruling out the diagonal choice $L(gamma)$. We also require a formula denoting $P$ exactly. Choosing the formula language before constructing the resource algebra avoids the size obstruction.
