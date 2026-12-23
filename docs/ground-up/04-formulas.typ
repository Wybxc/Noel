#import "layout.typ": *
#import "symbols.typ": *

= A resource model built on formulas <signatures>

The worker needs to compare assertions. It suffices to compare formulas, provided each formula denotes its assertion exactly.

== Interpreting formulas after building the model <codes>

Following the construction of non-step-indexed invariants @matsushita and Nola's approach to ghost state @nola[§§2.2 and 3], we first fix a type $C$ of well-founded formulas. When a formula sits inside a resource as inert data, we call it a *code*. An agreement bank stores codes of type $C$ before they have any meaning. Once the resource algebra $M(C)$ exists, we define assertions as predicates over it and assign each formula its denotation.
$ C, quad M(C), quad A=asrt(M(C)), quad den(dot) : C -> A. $

The magic wand shows what this separation buys. Semantically it is antitone in its antecedent, yet syntactically both arguments are ordinary subtrees of a well-founded formula. Interpreting $C$ into $A$ therefore proceeds by plain structural recursion, without solving a fixed-point equation for an order-reversing connective.

A dependency remains in the other direction. Because the invariant in @naming contains a receipt, a formula for its body must state that the owner holds an agreement element at a particular name.

== One name for a family of assertions <arities>

A library wants to save an entire family $P : I -> A$ under one ghost name $gamma$. Two indices can select a command's precondition and postcondition. A singleton gives the receipt from @naming. One name lets clients compare the whole family at once.

Agreement over an $I$-indexed family of codes uses the algebra $Agree(I -> C)$, whose elements are sets of payloads represented as predicates of type
$ (I -> C) -> "Prop". $
Putting this carrier in a constructor of $C$ places $C$ to the left of the outer arrow. This negative occurrence violates strict positivity.

The library only needs to build *singletons*. One operation $o$ with child positions $Arg(o)=I$ suffices. Its formula is $atom(o,k)$, where $k : I -> C$ supplies a subformula at each position.

The library specifies how to construct the singleton at any type $D$ of codes. For $l : I -> D$, set $emit_D (o,l)=ag(l)$ in $Agree(I -> D)$. Once the grammar exists, take $D=C$. In the model with just this user algebra we obtain
$ den(atom(o, k)) = Own(ag(k)), $
where $Own$ asserts ownership of the user resource, with the unit in every registry component. Inside a bank, pairing $o$ with a ghost name $gamma$ lifts that local resource to the named ownership assertion $ghost(ag(k), gamma)$.

Using the denotation of @representable, fix by classical choice a code $c_Q$ with $den(c_Q)=Q$ whenever possible. Otherwise take the formula for false. Put $k_P (i)=c_(P(i))$. Choosing once avoids conflicts between equivalent but distinct formulas. A pure check in the receipt excludes false matches through the fallback.
$ (gamma saved P) eqdef pure(forall i in I. med den(k_P (i)) = P(i)) and ghost(ag(k_P), gamma). $
If receipts for $P$ and $Q$ coexist at $gamma$, validity of the agreement fragments forces $k_P=k_Q$ as functions. Combining that equality with the pure checks gives $P(i)=den(k_P (i))=den(k_Q (i))=Q(i)$ for every $i$, hence $P=Q$.

Even an infinite family fits under one atom. Its children are existing formulas indexed by $I$. This construction never asks the grammar to quantify over the assertions it will eventually denote.

== Separating operations from interpretation <signature>

A signature $Sigma$ generalizes this split. On the syntax side, $Sigma$ gives a set of operations $Op$ and, for each $o in Op$, a type $Arg(o)$ indexing its children. On the interpretation side, a library supplies a resource algebra $M_Sigma (D)$ for each code type $D$ and a function $emit_D$ turning an operation and its child codes into an element of $M_Sigma (D)$.

#formal(<fig-codes>)[From a signature to an assertion space. The middle group defines the inductive type of formula codes $C_Sigma$.][
  *Operations, positions and interpretation*
  $ o in Op quad quad i in Arg(o) quad quad k : Arg(o) -> D $
  $ emit_D : product_(o in Op) ((Arg(o) -> D) -> M_Sigma (D)) $
  *Formulas*
  $ c,d ::= &pure(phi) med bar.v med atom(o,k) med bar.v med c and d med bar.v med c or d med bar.v med c sep d med bar.v med c wand d med bar.v med always c \
             &bar.v med (forall n. med b(n)) med bar.v med (exists n. med b(n)) med bar.v med rawinv(ns,c), \
    k : &Arg(o) -> C_Sigma, quad b : NN -> C_Sigma $
  *Resources and assertions*
  $ U_Sigma = M_Sigma (C_Sigma) quad quad R_Sigma=Res(U_Sigma,C_Sigma) $
  $ iProp_Sigma=asrt(R_Sigma) $
]

The inductive type $C_Sigma$ in @fig-codes covers both higher-order and first-order libraries. The saved predicate in @arities uses one operation with positions $I$. An ordinary resource algebra $M$ needs no subformulas. Its elements serve as operations, $Arg(o)$ is empty for every $o$, and $emit_D (o, k) = o$ in the constant algebra $M$.

In @fig-codes, a pure leaf holds an ambient proposition, an atom pairs an operation with children indexed by $Arg(o)$, and each quantifier branches over $NN$. Supplying only fixed $NN$ binders is a design choice that keeps the grammar compact. Other fixed small index types would also work, provided they do not depend on $C_Sigma$. A tree may have infinitely many immediate children, yet every child is structurally smaller than its parent.

Fixing $Arg(o)$ in advance keeps the occurrences of $C_Sigma$ strictly positive. The resource carrier can still use its parameter negatively, as in @arities, because it plays no part in defining the trees.

A library supplies an algebra and $emit_D$ for each $D$. Because each model works at one fixed $D$, the author need never lift arbitrary functions $D -> D'$ through $M_Sigma$, prove functor laws or show that $emit_D$ commutes with the lifting. For example, mapping a set of code families along a function that identifies two codes can turn conflicting singletons into compatible ones. Our construction requires no theorem transporting agreement along such maps.

With $C_Sigma$ in hand, we instantiate $U_Sigma = M_Sigma (C_Sigma)$ and extend it to $R_Sigma$ with an invariant registry, persistent claims about its entries, and permissions controlling access. The constructor $rawinv(ns, c)$ records only a namespace $ns$ and a code $c$, asserting a persistent claim that some name in $ns$ refers to $c$. Alongside the authoritative registry, the claim must match a registered entry, yet it grants no access to the body. Opening also requires the name's permission from the mask (@invariants).

== Combining libraries in one model <embeddings>

The job slot needs a heap bank and a saved-proposition bank. To give an operation its own instance in a bank, pair it with a name $gamma$ and interpret the pair as a singleton map at $gamma$. To combine libraries, form the tagged sum of their operations, keeping each operation's child positions. At each $D$ the combined algebra is a product. The tag selects which component receives the emitted resource and the other receives the unit.

Ownership formulas must target the same global component as the resources a library allocates. In Lean, a single membership path `InG` determines both the operation injection $j_"op"$ and the resource embedding $j$. With the name included in $o$, they agree for every $o$ and $k$.
$ emit_D^"global" (j_"op" (o), k) = j(emit_D^"bank" (o, k)). $
Induction on the path proves this equation, since both sides coincide at the bank and each enclosing sum selects the exact component targeted by the embedding. Distinct roles separate otherwise identical banks.

A library also proves local updates in its own algebra $X$ before other banks and the invariant registry are added. Reusing those proofs in a larger algebra $Y$ relies on an embedding $j : X -> Y$ with a projection $p$ satisfying
$ Valid_Y (j(a) dot f) <==> Valid_Y (f) and Valid_X (a dot p(f)). $
The forward implication lets us apply the local update to the projected frame $p(f)$. The reverse implication certifies the result against the entire frame $f$. The induced assertion map $j_!$ preserves ownership and separating conjunction and satisfies
$ j_!(upd P) tack.r upd (j_! P). $
@transport proves these statements and gives the adjunction characterizing $j_!$.

Throughout this transport, the code type $D$ stays fixed. A library parameterized by its membership path works in any larger signature containing its bank. Moving an existing handle into that model would be a different operation. The type of formulas can change, and we would have to relate the two interpretations.
