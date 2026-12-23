#import "layout.typ": *
#import "symbols.typ": *

= Ghost state and its limits <resources>

A worker can copy its receipt and cannot copy its full permission to a cell. At the level of the machine both capabilities are invisible. What makes one duplicable and the other exclusive? We answer this first for ordinary data, following the presentation of resource algebras in Iris @iris[§3].

== Resource algebras <algebras>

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

A discrete unital resource algebra consists of a commutative monoid $(M,dot,eps)$, a validity predicate $Valid$ and a total core operation $a mapsto abs(a)$. @fig-ra gives the extension preorder and the laws for validity and the core.
Separation algebras express compatibility by a partial composition @la. Here composition is total and validity distinguishes the combinations that can coexist. This choice lets us rearrange factors before proving compatibility. The core is the part that survives when only reusable information may be retained. For example, $abs(a) dot abs(a)=abs(a)$ by applying the first core equation at $abs(a)$ and using idempotence.

A local change must remain possible however the rest of the machine divides up its resources. Read the last line of @fig-ra from left to right. Whatever frame $f$ is compatible with $a$ must admit a compatible replacement from $B$. Write $a leadsto b$ for a singleton target. The order of the quantifiers makes allocation possible. The final name can depend on the finite set of names used by the frame. It need not be chosen before seeing that set.

*Exclusive ownership.* In $Ex(X)$ take a unit, one element $ex(x)$ per $x in X$ and a conflict element. A product of two nonunits is a conflict. Only conflict is invalid. All cores are the unit. We have $ex(x) leadsto ex(y)$ because the only compatible frame is the unit. Even a second copy of $ex(x)$ is incompatible with the first.

*Agreement.* In $Agree(X)$ take subsets of $X$ with union, empty unit and identity core. A set is valid when it has at most one member. Write $ag(x)$ for the singleton. Then
$ ag(x) dot ag(x) = ag(x), quad
  Valid(ag(x) dot ag(y)) ==> x=y. $
These facts explain the value of receipts. They also explain why $ag(x) leadsto ag(y)$ fails if $x != y$. The observer holding a second $ag(x)$ is a compatible frame before the change and an incompatible one afterwards. Independence of readers prevents a writer from silently changing their common fact.

*Products and finite maps.* A product uses all operations and validity componentwise. A finite partial map $K fmap M$ uses absence as the pointwise unit, combining overlapping entries with the operation of $M$. Its core preserves the domain and takes cores of the payloads. One can use all maps into an option type as the carrier and put finiteness of the domain in validity. The domain of a product is the union of the domains, so a factor of a valid product still has finite support.

*Authority and fragments.* To relate a global fact to distributed claims, combine an exclusive authoritative component $auth a$ with a monoidal fragment $frag b$. In the standard inclusion construction a combined state is valid when $Valid(a)$ and $b incl a$. Without an authority one checks $Valid(b)$. Multiplying two authorities always fails validity. A valid authority can therefore constrain arbitrarily many separately owned fragments. We use this pattern with concrete compatibility predicates. For example, in @linking a fragment asserts both a value *and* a quantitative bound on access to a location. To change the cell one must rule out all positive shares of its old value in the frame.

== Global ghost state <banks>

As in the global resource construction of Iris @iris[§3.2], two libraries can request the very same algebra and still need independent state. Let $M_i$ describe the kind of resource requested by role $i$. For a finite layout take
$ U = product_i (NN fmap M_i). $
A role selects a component and a name selects a slot within that component. We call one component a bank. An element at name $gamma$ with payload $a$ denotes a singleton finite map in the selected bank and a unit everywhere else. We write $ghost(a,gamma)$ for ownership of this resource. The name carries its role, so adjoining another bank with the same carrier is unambiguous when the roles differ.

A present entry containing $eps$ differs from absence. Presence persists even when a payload is reduced to its core. In particular the empty bank cannot be decomposed into a fresh allocated slot and a remainder. Creating a slot requires an update.

#lemma[Allocation][
  Let $g$ assign a valid element of a bank's payload algebra to each possible name of that role. From the unit we can update to some singleton $[gamma arrow.l g(gamma)]$ in that bank.
]
#proof Fix a compatible global frame. Its projection into this bank is valid, hence has finite domain. Choose a natural number outside that domain. At the new coordinate validity follows from the hypothesis on $g$. All old coordinates and all other banks are unchanged. Adding one entry preserves finite support. This is the witness required by the update relation. #qed

The corresponding assertion rule is $tack.r upd exists gamma. med ghost(g(gamma),gamma)$. It illustrates the division of work. A library requests a bank and proves a local validity or update fact. The program that links the libraries chooses a product and a path to the bank. The proof that the local fact survives arbitrary frames of the product is shared. @signatures generalizes both the path and the payload to resources with assertion arguments.

== Higher-order ghost state <paradox>

Can we obtain the receipts of @tour by choosing $M_i=Agree(A)$, where $A$ is the space of assertions? Two difficulties arise. One concerns the size of a candidate domain, the other concerns what could be deduced from its rules.

*Size.* For a fixed $M$, consider the upward-closed predicates on valid elements, written $asrt(M)$. Suppose we could choose a set $A=asrt(M(A))$ with an independent agreement component containing arbitrary elements of $A$. At a fixed name let $r_P$ be the valid singleton for $ag(P)$ with all other components empty. For each subset $D subset.eq A$ form the upward-closed predicate
$ T_D (r) quad "iff" quad exists P in D. med r_P incl r. $
Since $r_P incl r_Q$ forces $P=Q$, testing $T_D$ at $r_Q$ recovers whether $Q in D$. This injects the power set of $A$ into $A$, in contradiction with Cantor's theorem. This is an argument about the proposed *full predicate* model with independent singleton resources. It says nothing about models that change the observations, restrict the predicates or store a smaller domain. In particular Knaster–Tarski gives fixed points of endomaps on an existing complete lattice. It cannot supply the set on which this construction depends.

*Rules.* There is also a direct logical obstruction. Consider the named-proposition paradox @iris[§3.3]. Suppose receipts are persistent, agree immediately, and can be allocated for an arbitrary assertion chosen as a function of the fresh name. Form
$ L(gamma) &eqdef exists P. med (gamma saved P) sep always(P => fls), \
  D(gamma) &eqdef (gamma saved L(gamma)). $
In the presence of $D(gamma)$, assuming $L(gamma)$ yields a receipt for some $P$ together with a persistent refutation of $P$. Agreement identifies $P$ with $L(gamma)$, contradicting the assumption. Because $D(gamma)$ is persistent we have proved $always(L(gamma) => fls)$ from it. But then $D(gamma)$ itself, together with this refutation, witnesses $L(gamma)$. Hence $D(gamma)$ is impossible. Unrestricted dependent allocation would create just such a receipt.

Iris puts the agreement conclusion under a later modality @iris2[§4.3]. Noel keeps immediate agreement and checks a premise on what the allocator can name. To allocate the problematic receipt one would have to exhibit a representation for $L(gamma)$. Quantification over all semantic assertions has no general representation rule. The next two sections construct the model that makes this restriction precise.
