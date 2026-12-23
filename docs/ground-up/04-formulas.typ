#import "layout.typ": *
#import "symbols.typ": *

= Formula-indexed resource models <signatures>

== Indirection through formulas <codes>

The key ordering of the definitions comes from work on non-step-indexed invariants @matsushita and the design of Nola @nola[§§2.2 and 3]. Choose a type $C$ of well-founded descriptions before forming the resource algebra. A receipt can then record an element of $C$ by ordinary agreement. The order of construction is
$ C, quad M(C), quad A=asrt(M(C)), quad den(dot) : C -> A. $
The last step interprets a code as an upward-closed predicate on *the resources that have already been constructed*. This order is important even when a description contains no resource atoms. Consider a code for $P wand Q$. Both children are subtrees, although the semantic operation is antitone in its first argument. Structural recursion can interpret both. No fixed point of a map antitone in $P$ is required.

A closed grammar chosen once for the entire project would leave a difficulty. A library for saved predicates would need a constructor for predicates. A library for a pair of saved propositions might ask for a second constructor. A global enumeration would force the libraries to know about one another. We want to determine the grammar from independently given resource descriptions.

== One argument, two arguments, a family <arities>

An assertion can describe one object, two related objects, or every element of an interface indexed by $I$. The corresponding payload algebras are
$ Agree(C), quad Agree(C times C), quad Agree(I -> C). $
The last includes the first two by taking $I$ to be a singleton or a two-element set. It can also use an infinite $I$. A fragment agrees on a *whole function* of codes. In contrast, a bank of individual names for each index would permit independent allocation. The choice affects how a client can split and share the resource.

The syntax of the general construction only needs to know that an operation has one child per $i in I$. Its semantics needs to know that the children form one agreement element. This distinction is particularly useful here. Our concrete carrier for $Agree(D)$ is a predicate $D -> "Prop"$, which puts $D$ to the left of an arrow. Directly making this carrier a field of a recursive constructor would defeat the simple positivity argument.

== Extensible signatures <signature>

#formal(<fig-codes>)[From a signature to a type of assertions. The middle group generates $C_Sigma$ inductively.][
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

A signature $Sigma$ consists of a type of operations $Op$, a type $Arg(o)$ of positions for each $o in Op$, and a resource algebra $M_Sigma (D)$ for each possible code type $D$. It also supplies the function $emit_D$ of @fig-codes. The notation $emit_D (o,k)$ means the resource emitted for operation $o$ with arguments $k$. A first-order algebra $M$ takes $Op=M$, no argument positions, constant carrier $M$, and returns the operation itself. The family above takes one operation with $I$ positions and emits $ag(k)$. Both use the same grammar.

The middle of @fig-codes gives the grammar of the *least* type $C_Sigma$. The metavariable $k$ supplies the children of an atom, and $b$ supplies the instances of a binder. We give the symbols their logical meaning in @base.

A pure leaf contains a proposition of the ambient mathematics. A binder has one subtree for each natural number. Trees can have infinitely many immediate children. Well-foundedness means one can recurse on the children. In particular, the type of positions is determined before the type of trees. The recursive type occurs only in the codomain of the child functions. There is no requirement to map an arbitrary function $D -> D'$ through $M_Sigma$. Even the agreement graph just discussed is permitted.

The last two lines of @fig-codes complete the construction. Only once we have $C_Sigma$ do we instantiate the parameter $D$ with it. Here $Res(U,C)$ extends the user component $U$ by a finite table of codes, duplicable claims about entries, and tokens controlling access to them. @invariants gives the validity condition. For now observe that even the invariant constructor $rawinv(ns,c)$ can denote a claim that *an entry containing $c$ exists*. Its meaning uses the table algebra. It need not unfold the stored assertion to explain a reference to the entry.

== Composition and embedding <embeddings>

A sum of signatures uses tagged operations and the corresponding positions. Its resource algebra at $D$ is a product. Emission goes to the chosen side with the other component set to the unit. A bank adds a role-indexed name $gamma$ to the operation and emits a singleton map at that name. For example, a heap library and a library for receipts can occupy the left and right components of a single sum.

One membership path, called `InG` in Lean, records a bank and its position in the sum. It determines both the injection of local operations into the grammar and an embedding $j$ of the local bank into global resources. If $o$ includes the name, emission obeys
$ emit_D^"global" (j_"op" (o),k) = j(emit_D^"bank" (o,k)). $
Induction on the path proves the equation. At the bank it is reflexive. Passing through a sum adds the same tag to the operation and the same unit component to the emitted resource. Thus a code for local ownership and the assertion for that ownership refer to the same slot. The role distinguishes banks with identical payload types. The path supplies a particular occurrence. No uniqueness of arbitrary repeated paths is needed for this equation.

*What a resource embedding must preserve.* Fix $D$ and write $X,Y$ for the smaller and larger algebras. The embedding preserves the unit, multiplication and core. There is a validity-preserving projection $p$ with $p(j(a))=a$. The crucial frame law is
$ Valid_Y (j(a) dot f) <==> Valid_Y (f) and Valid_X (a dot p(f)). $
For inclusion into the left component it follows by expanding validity of a pair. The law composes by projecting the frame through both embeddings. It also implies reflection of validity by taking the frame to be the unit.

For assertions $P$ on $X$ and $Q$ on $Y$, use the following two changes of carrier, quantifying only over valid elements.
$ (j^* Q)(a) &eqdef Q(j(a)), \
  (j_! P)(r) &eqdef exists a. med j(a) incl r and P(a). $
Restriction tests the larger assertion on the embedded resource. The other direction permits extra resources by upward closure. It is essential that restriction uses $j$ here. The projection $p$ will do a different job in the proof of the update law.

#prop[Transport along a resource embedding][
  The two operations form an adjunction. Moreover
  $ j_! P tack.r Q &quad "iff" quad P tack.r j^* Q, \
    j_! Own(a) &= Own(j(a)), \
    j_!(P sep P') &= j_! P sep j_! P', \
    j_!(upd P) &tack.r upd (j_! P). $
]
#proof For the adjunction test the forward implication at $j(a)$. In the converse direction use the witness $a$ and upward closure of $Q$. The ownership equation follows because $j$ preserves extension and reflects validity. Splitting a small witness and embedding both factors proves one inclusion for separation. Conversely combine the two small witnesses. The image of their product is contained in the large resource, so the product is valid by reflection.

For the update take a witness $a$ and absorb any unused large resource into the frame $f$. Project $f$ to $p(f)$, run the small update and obtain $b$ satisfying $P$. The frame law first justifies using $p(f)$ and then ensures that $j(b)$ can coexist with *all* of $f$. This proves the displayed direction. #qed

For example, a local update proved at one bank still holds with an entire invariant registry in the frame. The same proof says nothing about translating a stored code after changing $Sigma$. The code type may itself have changed. A library can be instantiated at a new layout. Transferring an already allocated handle would require a separate relation between the two models.
