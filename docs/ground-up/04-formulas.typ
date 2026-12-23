#import "layout.typ": *
#import "symbols.typ": *

= A resource model indexed by formulas <signatures>

For the worker to use agreement, two receipts with the same name must identify the same assertion. It would suffice for them to identify the same *formula*, provided we could interpret that formula unambiguously as an assertion. This observation lets us define the resources before we know what an assertion is.

== Interpreting a formula after constructing the model <codes>

Following the construction of non-step-indexed invariants @matsushita and the approach of Nola @nola[§§2.2 and 3], we first choose a type $C$ of well-founded formulas. We call a formula a *code* when we use it as data in a resource. An agreement bank can already store such data. Once we have constructed the resource algebra $M(C)$, we can define assertions and give each formula its denotation.
$ C, quad M(C), quad A=asrt(M(C)), quad den(dot) : C -> A. $

Consider the magic wand. Although its semantic interpretation is antitone in the antecedent, both arguments of a syntactic wand are subtrees of the formula. We can therefore interpret them by structural recursion, without solving a fixed-point equation for an operation that reverses the order in one argument.

The type of formulas still has to accommodate the resources we choose to build. For example, the invariant in @naming contains a receipt. A formula for its body must be able to say that the owner holds a particular agreement element at a particular name.

== From a saved proposition to a family of assertions <arities>

For a single saved proposition we could add one constructor to the grammar. Its fields would be a name $gamma$ and a subformula $c$. Its denotation would be $ghost(ag(c),gamma)$, ownership of the agreement element at that name. Equality of the stored codes would then imply equality of their denotations.

Now consider a library that wants one name for a pair of assertions, such as the precondition and postcondition of a command. Agreement on the pair lets clients compare both components at once. A library for an indexed predicate needs the same guarantee for every index in some type $I$. The three payload algebras are
$ Agree(C), quad Agree(C times C), quad Agree(I -> C). $
A singleton index type recovers the first case and a two-element type recovers the second. The last construction also admits infinitely many indices. A client holds one agreement element for the entire family. With a separate name at each index, clients could instead allocate and share the entries independently.

Adding a constructor for each such library would make the definition of formulas depend on the collection of libraries in use. A tempting alternative is to let each library supply its own resource type and put an element of that type directly in a formula. Agreement shows why this is problematic. Its carrier consists of sets, so the carrier for a saved predicate can be written as
$ (I -> C) -> "Prop". $
The occurrence of $C$ to the left of the outer arrow would violate strict positivity in an inductive definition of $C$.

For a formula it suffices to record *which* operation to perform and to supply its children as a function of type $I -> C$. The library can form the singleton agreement element from those children once the formula type exists.

== Extending the grammar with resource operations <signature>

A signature $Sigma$ separates these two tasks. To form a tree we need a set of operations $Op$ and, for each $o$, a type $Arg(o)$ indexing its children. To interpret an operation the library supplies a resource algebra $M_Sigma (D)$ for each type $D$ of codes and a function $emit_D$ that constructs an element of that algebra from the operation and its arguments.

#formal(<fig-codes>)[From a signature to a type of assertions. The middle group defines the inductive type $C_Sigma$.][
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

For the saved predicate of @arities there is a single operation with positions $I$. At a parameter $D$ we take $M_Sigma (D)=Agree(I -> D)$ and $emit_D (o,k)=ag(k)$. At the other extreme, an ordinary resource algebra $M$ needs no children at all. Its elements serve as the operations, $Arg(o)$ is empty, and $emit_D (o,k)=o$ in the constant algebra $M$.

Both examples use the same inductive definition in @fig-codes. A pure leaf records a proposition of the ambient mathematics. An atom records an operation and a family of subformulas. A quantified formula likewise has one subtree for each natural number. A tree may have infinitely many immediate children, but each child is structurally smaller than its parent. Since the positions are fixed in advance, the formula type occurs only in strictly positive positions. Even a resource algebra with the negative occurrence in @arities is admissible. We never need an operation mapping arbitrary functions $D -> D'$ through $M_Sigma$.

Once we have $C_Sigma$, we instantiate the resource algebra at this type to obtain $U_Sigma=M_Sigma (C_Sigma)$. The full algebra $R_Sigma$ extends $U_Sigma$ with an invariant registry, persistent claims about its entries and permissions controlling access. This explains the last constructor in the grammar. The formula $rawinv(ns,c)$ can assert that the registry has an entry for $c$ in namespace $ns$. To interpret that claim we need only the registry. The proof that we can temporarily obtain $den(c)$ from the entry will depend on the access protocol in @invariants.

== Combining libraries in a single model <embeddings>

The job slot needs a heap and a bank of saved propositions. A library for either component can specify its resource operations independently. To give a bank its own namespace, we pair each operation with a name $gamma$ of the bank's role and interpret the pair as a singleton map at $gamma$. To combine two signatures we take the tagged sum of their operations, keeping the positions of the selected operation. At each $D$ the combined algebra is a product. The selected component receives the emitted element and the other receives the unit.

Two choices must agree when a library uses its bank. The formula for ownership must refer to the same component as the resource that the library allocates. A single membership path, `InG` in Lean, determines both the injection $j_"op"$ of bank operations and the embedding $j$ of bank resources. Including the name in $o$, we have
$ emit_D^"global" (j_"op" (o),k) = j(emit_D^"bank" (o,k)). $
This equation follows by induction on the path. At the bank the two sides coincide by definition. At each enclosing sum the tag selects precisely the component into which the embedding places the resource. Roles distinguish otherwise identical banks, and the equation holds for any chosen occurrence.

A library may have proved a local update before the invariant registry was added. To use it in the full model we must account for frames containing entries of that registry. For an embedding $j : X -> Y$ with projection $p$, the essential condition is
$ Valid_Y (j(a) dot f) <==> Valid_Y (f) and Valid_X (a dot p(f)). $
We can now apply the local update to the projected frame $p(f)$ and use the condition again to show that the result is compatible with the entire frame $f$. The corresponding operation $j_!$ on assertions preserves ownership and separating conjunction and satisfies
$ j_!(upd P) tack.r upd (j_! P). $
@transport proves these statements and gives the adjunction that characterizes $j_!$.

Throughout this argument the code type $D$ stays fixed. We can instantiate the same library in a different signature, but its formulas may then have a different type. Transporting an already allocated handle between the two models would require a relation between their interpretations.
