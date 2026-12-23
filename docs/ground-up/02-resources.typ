#import "layout.typ": *
#import "symbols.typ": *

= What an invariant must remember <resources>

A thread writes $1$ to a shared memory cell $d$ and immediately reads it back. Even if both instructions are atomic, another thread may write $0$ between the two, so we cannot expect the read to return $1$. Suppose, however, that every writer stores either $0$ or $1$. We can then count on reading a bit, regardless of how many threads have access to the cell or how their executions are interleaved.

Concurrent separation logic expresses this common restriction on the writers through an *invariant*, whose body in this case is
$ I eqdef (d mapsto 0) or (d mapsto 1). $
Here $d mapsto v$ asserts full ownership of the cell at address $d$ with contents $v$. To verify an atomic store, a thread *opens* the invariant and obtains $I$. Both disjuncts give it the ownership necessary to perform the store. After writing $1$, the thread holds $d mapsto 1$ and can *close* the invariant by establishing the right disjunct of $I$. This is where it gives up ownership of the cell. Its subsequent read requires opening the invariant again, by which time either disjunct may hold.

Both threads need evidence that the invariant has been established and will be available to open. We call this evidence a *handle*. Giving each thread a handle is harmless. Giving each a copy of $I$ would give them both full ownership of the same cell. A model of invariants must explain how each thread can retain its handle throughout the computation while the ownership needed to establish the body passes from one thread to another.

== Recording an invariant

We can organize the invariants established during a proof into a finite table. Each invariant receives a fresh name $iota$, and the corresponding row records the assertion that must be restored whenever the invariant is closed. A handle for our shared bit records the fact that row $iota$ specifies $I$. This fact remains true when the contents of $d$ change and when new invariants are added to the table. The table and the claims about its rows are *ghost state*. They exist only in the proof and take up no space in the running program.

For a library of shared bits, the table need not record much information. It would suffice to store the address $d$ and reconstruct $I$ from it. A general invariant library must accommodate assertions chosen by its clients, for which it has no such predetermined recipe. In particular, a client might include the handle of one invariant in the body of another. Recording assertions directly in the table would then make the resources that constitute the ghost state depend on predicates over those same resources. We can see the difficulty most clearly by looking at the resources a handle would have to contain.

== Ownership and agreement <algebras>

Separation logic combines the resources of two threads only when their claims are compatible. A separation algebra @la can express this restriction by leaving some products undefined. Following Iris @iris[§3], we use a discrete unital *resource algebra*. It consists of a commutative monoid $(M,dot,eps)$, a predicate $Valid$ selecting the valid products, and a *core* $abs(a)$ specifying the part of $a$ that can be shared. The extension relation $a incl b$ says that $b$ contains $a$ and possibly more. @fig-ra gives the laws. In particular, $abs(a) dot a=a$, so a thread can hand out the core and retain the whole of $a$.

#formal(<fig-ra>)[A discrete unital resource algebra $M$ and updates to a set $B subset.eq M$.][
  *Extension and validity*
  $ a incl b quad "iff" quad exists c. med b=a dot c $
  $ Valid(eps) quad quad Valid(a dot b) ==> Valid(a) $
  *Core*
  $ abs(a) dot a = a quad quad abs(abs(a))=abs(a) quad quad a incl b ==> abs(a) incl abs(b) $
  *Frame-preserving update*
  $ a leadsto B quad "iff" quad
    forall f. med Valid(a dot f) ==> exists b in B. med Valid(b dot f) $
]

Two small algebras capture the distinction in the bit example. In the exclusive algebra $Ex(X)$, an element $ex(x)$ is compatible only with the unit. Its core is the unit, and the product of two copies of $ex(x)$ is invalid. Full ownership of a heap cell has the same exclusivity property. For claims about the invariant table we want any number of copies to coexist as long as their payloads agree. The *agreement algebra* $Agree(X)$ consists of subsets of $X$, with union as composition, the empty set as unit and the identity as core. A set is valid if it contains at most one element. Writing $ag(x)$ for the singleton $\{x\}$, we have
$ ag(x) dot ag(x)=ag(x), quad Valid(ag(x) dot ag(y)) ==> x=y. $

Now consider what each owner can change. A *frame-preserving update* $a leadsto B$ permits the owner of $a$ to replace it with some element of $B$, provided that the replacement remains compatible with any *frame* $f$ that could coexist with $a$. The replacement can depend on $f$. For a singleton target we write $a leadsto b$. Exclusivity gives $ex(x) leadsto ex(y)$ for any $y$, since there is no compatible non-unit frame to consider. For an agreement element, however, $ag(x) leadsto ag(y)$ fails for $y != x$. Even if no copy has actually been distributed, the frame $ag(x)$ is compatible with the original resource and would become incompatible with the replacement.

== The size of the assertion space <paradox>

This suggests a straightforward design. Take the payload of the agreement algebra to be the assertion recorded under a given name. Before we consider how to open an invariant, we run into a problem defining the resources themselves.

Write $asrt(M)$ for all upward-closed predicates on valid elements of $M$. A predicate is upward closed if its truth at a resource $r$ implies its truth at every valid extension of $r$. Suppose the resource algebra admits agreement over its own assertion space $A=asrt(M)$. Fix a name $iota$ in an independent agreement component. For each assertion $P in A$, there would be a valid resource $r_P$ consisting of just the claim $ag(P)$ at $iota$. The agreement singletons are incomparable under extension, since $r_P incl r_Q$ forces $P=Q$.

We can use these resources to construct a distinct assertion for *every subset of $A$*. For $D subset.eq A$, define
$ T_D (r) quad "iff" quad exists P in D. med r_P incl r. $
Extension is transitive, so $T_D$ is upward closed and hence belongs to $A$. When evaluated at a resource $r_Q$, the assertion can hold only with $Q$ itself as the witness. Consequently,
$ T_D (r_Q) quad "iff" quad Q in D. $
The values of $T_D$ on the singleton claims thus determine $D$ uniquely. The construction injects the power set of $A$ into $A$, contradicting Cantor's theorem.

This argument relies on two properties of the proposed model. Every assertion has a separately observable, valid agreement singleton, and the assertion space contains all upward-closed predicates on valid resources, including the predicates $T_D$ that distinguish these singletons. A lattice fixed-point theorem presupposes an ordered set on which to work. Here the existence of such a set is itself at stake.

For the shared bit, all we needed to store was the address of the cell. The address exists independently of the assertion space. Let us try to find a language in which we can describe more interesting invariants just as independently.
