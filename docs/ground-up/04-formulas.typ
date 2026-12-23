#import "layout.typ": *
#import "symbols.typ": *

= A resource model built on formulas <signatures>

The worker proof uses agreement on receipts for the sole purpose of identifying two assertions. Suppose each receipt for $P$ stores a *formula* whose denotation is $P$. A bank that enforces equality of the stored formulas already gives us everything we need. Taking denotations yields equality of the assertions.

== Interpreting formulas after building the model <codes>

Following the construction of non-step-indexed invariants @matsushita and the approach of Nola @nola[§§2.2 and 3], we begin by fixing a type $C$ of well-founded formulas. When a formula sits inside a resource as inert data, we call it a *code*. An agreement bank can store codes of type $C$ before we have given them any meaning. Once we have constructed the resource algebra $M(C)$, we can define assertions over it and assign each formula its denotation.
$ C, quad M(C), quad A=asrt(M(C)), quad den(dot) : C -> A. $

Consider the magic wand. Semantically, it is antitone in its antecedent, yet syntactically both of its arguments are ordinary subtrees of the formula. Interpreting $C$ into $A$ therefore proceeds by plain structural recursion, without needing to solve a fixed-point equation for an operation that reverses order in one argument.

There is still a dependency in the other direction. The invariant in @naming contains a receipt, so a formula for its body must be able to state that the owner holds a particular agreement element at a particular name.

== One name for a family of assertions <arities>

An indexed predicate associates an assertion with each index in some type $I$. We would like a library to be able to save the entire family under a single ghost name. Working backwards from the resource the library needs reveals what to put in the formula language.

For a single saved proposition, we could add one constructor to the grammar carrying a name $gamma$ and a subformula $c$, with denotation $ghost(ag(c),gamma)$. Whenever two singleton agreement fragments at $gamma$ are jointly valid, their stored codes must be equal, and equal codes have equal denotations by ordinary congruence. A library for a command might instead want one name for a pair of assertions, its precondition and postcondition, so that clients can compare both components at once. For the indexed predicate we want the same guarantee across every index in $I$. The three payload algebras are
$ Agree(C), quad Agree(C times C), quad Agree(I -> C). $
A singleton index type $I$ recovers a single saved proposition, and a two-element type recovers a pair. The indexed form also handles infinitely many indices, giving a client one agreement element for the entire family. Assigning a separate name to each index would be a different design, since clients could then allocate and share entries independently.

Adding a dedicated constructor to the grammar for every such library would tie the definition of formulas to whichever libraries happen to be in use. A tempting alternative is to let each library supply its own resource algebra and place an element of that algebra directly inside a formula.

Try this with the saved predicate. The elements of an agreement algebra are sets of payloads, so the field we would have to put in a constructor of $C$ has type
$ (I -> C) -> "Prop". $
Here $C$ appears to the left of the outer arrow. Embedding this carrier directly in an inductive definition of $C$ violates strict positivity, so the definition cannot go through.

Look again at the singleton we want to store. To construct it we only need a family of child formulas $I -> C$. We can record the operation and its children in the tree, leaving the library to form the singleton once the type $C$ exists.

== Separating operations from interpretation <signature>

A signature $Sigma$ describes both sides of this construction. To build syntax trees, the signature supplies a set of operations $Op$ and, for each $o$, a type $Arg(o)$ indexing its children. To interpret those operations, the library supplies a resource algebra $M_Sigma (D)$ for each type $D$ of codes and a function $emit_D$ that constructs an element of $M_Sigma (D)$ from an operation and its child codes.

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

For the saved predicate of @arities, the signature has a single operation with positions $I$. At a code type $D$, we take $M_Sigma (D)=Agree(I -> D)$ and $emit_D (o,k)=ag(k)$. An ordinary resource algebra $M$ needs no subformulas at all. Its elements serve as the operations, $Arg(o)$ is empty for every $o$, and $emit_D (o,k)=o$ in the constant algebra $M$.

The same inductive definition of $C_Sigma$ in @fig-codes covers both examples. A pure leaf holds a proposition of the ambient mathematics, an atom pairs an operation with a family of subformulas indexed by $Arg(o)$, and each quantified formula branches over the natural numbers. A tree may have infinitely many immediate children, yet every child is structurally smaller than its parent.

Because the index types $Arg(o)$ are fixed in advance, $C_Sigma$ occurs only in strictly positive positions. Even a resource algebra with the negative occurrence from @arities is admissible, because $M_Sigma$ plays no part in defining $C_Sigma$. Nor do we ever need an operation lifting arbitrary functions $D -> D'$ through $M_Sigma$.

With $C_Sigma$ in hand, we instantiate the algebra at this type to form $U_Sigma=M_Sigma (C_Sigma)$. We then extend $U_Sigma$ to the full algebra $R_Sigma$ by adding an invariant registry, persistent claims about its entries, and permissions controlling access. This accounts for the last constructor in the grammar. The formula $rawinv(ns,c)$ asserts ownership of a persistent claim that some name in namespace $ns$ refers to $c$. When combined with the authoritative registry, this claim must match a registered entry. The claim alone gives us no access to the body. The proof that we can temporarily obtain $den(c)$ from the entry will rely on the access protocol in @invariants.

== Combining libraries in one model <embeddings>

The job slot uses both a heap and a bank of saved propositions. We would like to develop the two libraries independently and then use them together. To give a bank its own namespace, we pair each operation with a name $gamma$ of the bank's role and interpret the pair as a singleton map at $gamma$. To combine two signatures, we take the tagged sum of their operations while keeping the child positions of the selected operation. At each code type $D$, the combined algebra is a product, with the selected component receiving the emitted element and the other receiving the unit.

When a library uses its bank, two choices must line up. The formula asserting ownership must point to the same component of the global model as the resource that the library allocates. In Lean, a single membership path, `InG`, determines both the injection $j_"op"$ of bank operations and the embedding $j$ of bank resources. Including the name in $o$, the two agree for every $o$ and $k$.
$ emit_D^"global" (j_"op" (o),k) = j(emit_D^"bank" (o,k)). $
This equation follows by induction on the path. At the bank itself, both sides coincide by definition. At each enclosing sum, the tag selects the exact component into which the embedding places the resource. Roles distinguish otherwise identical banks, and the equation holds for any chosen occurrence.

A library may also prove a local update in its own algebra $X$ before the rest of the model and the invariant registry are added. To reuse that proof in a larger algebra $Y$, we must account for frames containing other banks and entries of the registry. For an embedding $j : X -> Y$ with projection $p$, the essential condition is
$ Valid_Y (j(a) dot f) <==> Valid_Y (f) and Valid_X (a dot p(f)). $
Given a global frame $f$ with $Valid_Y (j(a) dot f)$, the forward direction yields $Valid_Y (f)$ and $Valid_X (a dot p(f))$. We can now apply the local update in $X$ to the projected frame $p(f)$ and use the condition in reverse to show that the updated resource remains valid alongside the entire frame $f$. The induced operation $j_!$ on assertions preserves ownership and separating conjunction and satisfies
$ j_!(upd P) tack.r upd (j_! P). $
@transport proves these statements and gives the adjunction that characterizes $j_!$.

Throughout this argument, the code type $D$ stays fixed. We can instantiate the same library in a different signature, though its formulas may then have a different type. Transporting an already allocated handle between the two models would require a relation between their interpretations.
