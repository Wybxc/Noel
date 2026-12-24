#import "layout.typ": *
#import "symbols.typ": *

= Formulas and semantic assertions <base>

We can store the syntax of a program long before we have defined a semantics for it. Following Matsushita's construction of invariants @matsushita and the treatment of higher-order ghost state in Nola @nola[§§2.2 and 3], we apply this idea to the assertions recorded in our invariant table. We use the term *formula* for a syntactic tree and reserve *assertion* for a predicate on resources. The *code* stored in a table entry is the formula itself.

== Formula syntax for a fixed heap algebra <codes>

For now, let $U$ be a fixed algebra of heap resources, and let $a_v in U$ be the fragment for full ownership of $d$ with contents $v$. The formula for the shared bit is a tree with a disjunction at its root and two leaves carrying $a_0$ and $a_1$, respectively. Both leaves refer to elements of an algebra we already have. The tree itself remains unchanged when a thread writes $1$ to a cell containing $0$. Only the alternative that describes the current contents changes.

#formal(<fig-bit>)[Formulas over a fixed heap algebra $U$. Each $a_v$ represents full ownership of the cell at $d$ with value $v$.][
  *Formulas* $(c,c' in C, a in U, b : NN -> C)$
  $ c,c' ::= &pure(phi) med bar.v med atom(a) med bar.v med c and c' med bar.v med c or c' med bar.v med c sep c' med bar.v med c wand c' med bar.v med always c \
             &bar.v med (forall n. med b(n)) med bar.v med (exists n. med b(n)) med bar.v med rawinv(ns,c) $
  *Resources, assertions and denotation*
  $ R=Res(U,C), quad A=asrt(R), quad den(dot) : C -> A $
  *A shared bit*
  $ c_0 &= atom(a_0) quad quad &den(c_0) &= d mapsto 0 \
    c_1 &= atom(a_1) quad quad &den(c_1) &= d mapsto 1 \
    c_"bit" &= c_0 or c_1 quad quad &den(c_"bit") &= (d mapsto 0) or (d mapsto 1) $
]

The grammar in @fig-bit extends this description language to the connectives of separation logic. An ownership leaf $atom(a)$ carries an element of $U$, while a pure leaf $pure(phi)$ carries a mathematical proposition. Quantifiers have a child for each natural number. A tree may therefore have infinitely many immediate children, but it remains well founded, with every child structurally smaller than its parent. The constructor $rawinv(ns,c)$ describes an invariant handle by pairing a namespace $ns$ with the formula $c$ for the invariant body. Here too all we need is a tree. We can describe a handle before we have a table.

Having fixed the type $C$ of formulas, we extend the heap algebra $U$ to a full resource algebra $R=Res(U,C)$. Its additional components account for a finite table of formulas, claims about the entries in that table, and permissions for opening and closing invariants. We will see how these components work in @invariants. What matters here is that we need only the type $C$ to construct $R$. Once $R$ exists, we can take *all* upward-closed predicates on its valid elements as our assertion space. Only now do we give the formulas their meanings.

== Assertions over resources <assertions>

Write $r ⊨ P$ when an assertion $P$ holds at a valid resource $r$. Ownership of a resource $a$, written $Own(a)$, holds whenever $a incl r$. In the full model $R=Res(U,C)$, a heap fragment $a in U$ pairs with the unit of the invariant registry. We leave this unit implicit in $Own(a)$. For example,
$ d mapsto v eqdef Own(a_v) = Own((a_v,eps)). $
The two alternatives in $I$ are the cases $v=0$ and $v=1$.

The semantic clauses in @fig-bi work over any resource algebra $M$. In $A=asrt(M)$ entailment is inclusion. We write $tack.r P$ for $emp tack.r P$ and $P both Q$ for mutual entailment, which in this model coincides with equality. Unions and intersections give arbitrary joins and meets, including existential and universal quantification. Families $A^Gamma$ inherit the order pointwise (@indexed).

The logic of bunched implications (BI) @bi gives us two ways to combine assertions. The additive conjunction $P and Q$ tests both assertions on the same resource. The separating conjunction $P sep Q$ asks for compatible parts satisfying them separately. Upward closure lets us discard either part, so $P sep Q tack.r P$. Every resource extends the unit $eps$, so $emp$ holds everywhere. One consequence of this property, called *affineness*, is that ownership alone carries no obligation to free the cell on exit. In @race we will use it to discard the resources returned by a forked thread. The separating implication $Q wand S$, often called the *magic wand*, describes what we must hold to establish $S$ when given an additional resource satisfying $Q$. This gives the adjunction
$ P sep Q tack.r S quad "iff" quad P tack.r Q wand S. $
In particular, separating conjunction preserves arbitrary joins in either argument.

#formal(<fig-bi>)[Satisfaction in the affine model. The resources $r,s,t$ are valid. The frame $f$ ranges over all of $M$.][
  *Entailment and basic assertions*
  $ P tack.r Q &quad "iff" quad forall r. med r ⊨ P ==> r ⊨ Q \
    r ⊨ emp &quad "iff" quad eps incl r \
    r ⊨ pure(phi) &quad "iff" quad phi \
    r ⊨ Own(a) &quad "iff" quad a incl r $
  *Implication, separation and persistence*
  $ r ⊨ (P => Q) &quad "iff" quad forall s. med r incl s ==> (s ⊨ P ==> s ⊨ Q) \
    r ⊨ (P sep Q) &quad "iff" quad exists s,t. med s dot t incl r and s ⊨ P and t ⊨ Q \
    r ⊨ (P wand Q) &quad "iff" quad forall s,t. med r dot s incl t and s ⊨ P ==> t ⊨ Q \
    r ⊨ always P &quad "iff" quad abs(r) ⊨ P $
  *Basic update*
  $ r ⊨ upd P quad "iff" quad
    forall f. med Valid(r dot f) ==> exists t. med Valid(t dot f) and t ⊨ P $
]

In general, $P and Q$ need not entail $P sep Q$. Both assertions might describe full ownership of the same cell. The situation is different when one assertion depends only on the core of the resource. The box $always P$ tests $P$ at the core. If $r ⊨ always P and Q$, then $abs(r) ⊨ always P$ by idempotence of the core. Since $abs(r) dot r=r$, we may use the core to establish the boxed assertion while retaining the whole resource for $Q$. We thus obtain
$ always P and Q tack.r always P sep Q. $
An assertion $P$ is *persistent* if $P tack.r always P$. Consider a resource $r$ consisting of just the full share of the cell at $d$ with value $0$. Then $r ⊨ d mapsto 0$, but $abs(r)$ contains no share of the cell. Full ownership therefore fails this test. Every boxed assertion passes it, since taking the core twice gives the same result as taking it once. Together with the law above, this explains how a thread can keep the handle of an invariant while returning ownership of the cell.

The *basic update* $upd P$ takes the frame condition of @fig-ra into the logic. For every compatible frame we can change the resources we own so as to establish $P$ while leaving the frame intact.

#formal(<fig-base-rules>)[Proof rules of the affine assertion model. Equality and validity are pure propositions.][
  *Equality*
  #law-row(
    ("eq-refl", $tru tack.r pure(x=x)$),
    ("eq-subst", $pure(x=y) tack.r (Phi(x) => Phi(y))$),
  )
  *Separation*
  #law-row(
    ("sep-unit", $emp sep P both P$),
    ("sep-comm", $P sep Q tack.r Q sep P$),
    ("sep-assoc", $(P sep Q) sep R tack.r P sep (Q sep R)$),
  )
  #law-row(
    ("sep-mono", $P tack.r P' quad Q tack.r Q'$, $P sep Q tack.r P' sep Q'$),
    ("wand-intro", $P sep Q tack.r R$, $P tack.r Q wand R$),
    ("wand-elim", $P tack.r Q wand R$, $P sep Q tack.r R$),
  )
  *Ownership and validity*
  #law-row(
    ("own-op", $Own(a) sep Own(b) both Own(a dot b)$),
    ("own-unit", $tru tack.r Own(eps)$),
    ("own-core", $Own(a) tack.r always Own(abs(a))$),
  )
  #law-row(
    ("own-valid", $Own(a) tack.r pure(Valid(a))$),
    ("valid-op", $pure(Valid(a dot b)) tack.r pure(Valid(a))$),
    ("valid-persist", $pure(Valid(a)) tack.r always pure(Valid(a))$),
  )
  *Basic updates*
  #law-row(
    ("upd-mono", $P tack.r Q$, $upd P tack.r upd Q$),
    ("upd-intro", $P tack.r upd P$),
    ("upd-trans", $upd upd P tack.r upd P$),
  )
  #law-row(
    ("upd-frame", $Q sep upd P tack.r upd (Q sep P)$),
    ("upd-own", $a leadsto B$, $Own(a) tack.r upd exists b in B. med Own(b)$),
  )
  *Persistence*
  #law-row(
    ("box-mono", $P tack.r Q$, $always P tack.r always Q$),
    ("box-intro", $always P tack.r Q$, $always P tack.r always Q$),
    ("box-idem", $always P tack.r always always P$),
    ("box-elim", $always P tack.r P$),
  )
  #law-row(
    ("box-split", $always P and Q tack.r always P sep Q$),
    ("box-forall", $(forall x. med always P(x)) tack.r always forall x. med P(x)$),
    ("box-exists", $always (exists x. med P(x)) tack.r exists x. med always P(x)$),
  )
]

== Proof rules for assertions <base-laws>

Our basic judgment is entailment $P tack.r Q$. We use reflexivity, transitivity and the usual intuitionistic rules for the additive connectives and quantifiers. @fig-base-rules gives the rules for reasoning about resources, following Iris @iris[Fig. 11]. We interpret equality and validity as pure assertions. In particular, #rule-name[eq-subst] permits substitution even when $x$ and $y$ are themselves assertions.

Suppose a thread owns $a$ and wishes to update it to $b$ while retaining the resources described by $Q$. Once we have shown $a leadsto b$ in the algebra, we can complete the proof entirely within the logic.
$ Q sep Own(a) &tack.r Q sep upd Own(b) \
              &tack.r upd (Q sep Own(b)). $
The first entailment applies #rule-name[upd-own] to the singleton target $\{b\}$ under #rule-name[sep-mono]. The second uses #rule-name[upd-frame]. Transitivity gives the required update without inspecting any of the resources described by $Q$.

#lemma[Rules of the base logic][
  The entailments in @fig-base-rules hold under their stated premises for every resource algebra satisfying @fig-ra.
]
#proof
The separation rules follow from the monoid laws and the adjunction in @assertions. For #rule-name[own-op], a valid resource extending $a dot b$ gives a split with parts $a$ and $b$, both valid. Conversely, parts extending $a$ and $b$ have a product extending $a dot b$. Monotonicity of the core gives #rule-name[own-core], and downward closure of validity gives #rule-name[own-valid].

For #rule-name[upd-frame], include the resource satisfying $Q$ in the frame passed to the update. Restoring it gives $Q sep P$. For #rule-name[upd-own], every frame compatible with a resource extending $a$ is compatible with $a$ itself. The witness $b in B$ for that frame satisfies $Own(b)$. @ordinary gives the remaining update calculations.

For #rule-name[box-forall], the premise gives $P(x)$ at the same core $abs(r)$ for every $x$. Thus $abs(r)$ satisfies $forall x. med P(x)$. For #rule-name[box-exists], the witness at $abs(r)$ serves as a witness for $exists x. med always P(x)$ at $r$. For #rule-name[box-intro], apply #rule-name[box-idem] and lift the premise by #rule-name[box-mono].
#qed

Taking $Q=always P$ in #rule-name[box-split] gives $always P tack.r always P sep always P$. To obtain the first copy, #rule-name[box-intro] requires a persistent context. If $tack.r P$, we have $tack.r always P$ since $emp$ is persistent. This lets a library distribute a proved specification to all its callers. Each caller must still supply any ownership that the specification demands.

== Formula interpretation <representable>

With the full resource algebra and its assertion space in place, we can assign each formula $c$ a denotation $den(c)$ in $A=asrt(R)$. Pure propositions and the logical connectives are interpreted using the corresponding operations of the assertion logic. In particular,
$ den(c wand d) = den(c) wand den(d), quad
  den(forall n. med b(n)) = forall n. med den(b(n)). $
The wand illustrates why the distinction between formulas and assertions is useful. As an operation on assertions, it is antitone in its first argument, reversing the direction of entailment. A fixed-point construction relying on monotonicity would have to account for this reversal. Syntactically both arguments are simply smaller trees. We can interpret them by structural recursion and then apply the semantic wand to their denotations. Quantifiers are interpreted in the same way, by first interpreting all the child trees and then taking the meet or join of their denotations.

Ownership leaves and invariant handles refer directly to components of the resource algebra. Write $handle(iota,c)$ for ownership of a persistent claim that row $iota$ records the tree $c$, and $ns^arrow.t$ for the set of names belonging to the namespace $ns$. The corresponding interpretation clauses are
$ den(atom(a)) &= Own(a), \
  den(rawinv(ns,c)) &= exists iota in ns^arrow.t. med handle(iota,c). $
The first clause gives the formula for the shared bit its intended meaning, as displayed in @fig-bit. In the second clause, the child formula $c$ itself is the payload of the claim. A thread that holds this claim knows which tree the invariant table records, but does not thereby obtain ownership of the resources described by that tree. Hence two threads may both hold $den(rawinv(ns,c_"bit"))$ even though neither owns the cell. Replacing the handle by $den(c_"bit")$ would give both threads full ownership.

We call an assertion $P$ *exactly representable* if there is some formula $c$ such that $den(c)=P$ on every valid resource. The assertion describing the shared bit is exactly representable, as are the individual ownership assertions appearing in its body. For a general invariant library, however, exact representability is a substantial restriction. The grammar has no general constructor for a weakest precondition and can bind natural numbers only. A client may wish to quantify over postconditions. A pure leaf can express an arbitrary mathematical proposition, but its truth cannot depend on the current resource. A particular weakest precondition or quantified assertion might still be expressible in some other way. A library that accepts arbitrary client assertions has no guarantee of such a formula.
