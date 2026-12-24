#import "layout.typ": *
#import "symbols.typ": *

= Saved propositions and modular ghost state <signatures>

Suppose one module supplies a resource and another knows how to use it. If both modules use the same assertion $P$ in their interfaces, their proofs fit together by wand elimination.
$ P sep (P wand R) tack.r R. $
We can hide the resource together with its use under a single existential, obtaining a package of the form $exists P. med P sep (P wand R)$. Unpacking the existential supplies a common witness, so the client can apply the wand without recovering the definition of the resource.

Now suppose that the first module distributes access to its resource before the second module establishes how to use it, or that several independently verified modules supply different guarantees for the same hidden resource. If the first interface is $exists P. med P$ and the second is $exists Q. med Q wand R$, each hides its witness independently. On receiving the two packages, the client has no guarantee that the resource supplied by one is the resource required by the other. The first might have supplied $emp$ while the second expects $fls$. Hiding the assertion was harmless. What we lost in separating the packages was the connection between their witnesses.

== Saved propositions and immediate agreement

We can retain this connection by associating $P$ with a fresh *ghost name* $gamma$. We give both modules a copy of the persistent assertion $gamma saved P$, read “$P$ is saved at $gamma$”. The modules can independently hide their choice of assertion while exposing the common name. A client receiving both packages then holds
$ &(exists P. med (gamma saved P) sep P) sep
  (exists Q. med (gamma saved Q) sep (Q wand R)). $
It can unpack them independently and compare their claims about $gamma$. The *agreement* law we need is
$ (gamma saved P) sep (gamma saved Q) tack.r pure(P=Q). $
With this equality, the client can supply the resource from the first package to the wand in the second.

The name identifies the assertion. The first module still has to supply the resource. In particular, we can save the assertion $fls$ without thereby obtaining a proof of falsehood.

We adopt the notation for saved propositions from Iris 2.0 @iris2[§4.3], where combining claims about the same name yields an equivalence under a later modality. Related constructions in iCAP use fractions to track sharing @saved. Here we need to substitute one witness for the other immediately, before taking any program step.

Two different contracts $always Q_1$ and $always Q_2$ can each be represented by the formula for truth under their respective supports. The invariant handles let us recover the respective contracts, yet comparing the stored formulas tells us nothing about their equality. We therefore require assertions to be exactly representable when they are saved, so that agreement on the stored formula determines agreement on its denotation.

== Ghost name allocation <banks>

A resource algebra $M$ lets us maintain many independent instances of the same kind of resource by using a finite map $NN fmap M$ @iris[§3.2]. At a key common to two maps we combine the payloads using the operation of $M$. An absent key contributes nothing. The core keeps every key and takes the core of its payload, so even a key containing the unit differs from an absent key. Write $ghost(a,gamma)$ for ownership of the singleton map with $a$ at $gamma$, with units in the remaining components of the resource algebra.

#lemma[Allocation][
  Suppose $g(gamma)$ is a valid element of $M$ for every $gamma$. There is a frame-preserving update from the unit to the set of singleton maps $[gamma arrow.l g(gamma)]$.
]
#proof Fix a compatible frame. Since its map occupies only finitely many keys, we can choose $gamma$ outside its domain. Adding the valid element $g(gamma)$ at this key leaves every entry of the frame unchanged and produces a valid finite map.
#qed

The basic update law of @assertions gives $tack.r upd exists gamma. med ghost(g(gamma),gamma)$. The selected name may depend on the frame, and the newly allocated payload may itself depend on the name. This is useful when allocating ordinary resources, such as a record that is initialized with its own identifier. Extending the same freedom to arbitrary saved propositions, however, would allow the assertion being saved to refer to its own identity.

== Limits of name-dependent allocation with immediate agreement <diagonal>

Suppose we could allocate a fresh ghost name and save an arbitrary assertion depending on the name we had just chosen. Following the argument of Jung et al. @iris[§3.3], let $L(gamma)$ say that $gamma$ names a proposition we can refute.
$ L(gamma) &eqdef exists P. med (gamma saved P) sep always(P => fls), \
  D(gamma) &eqdef (gamma saved L(gamma)). $
The proposed allocation rule would allow us to obtain $D(gamma)$ for some fresh $gamma$. Because $D(gamma)$ is persistent, we could retain a copy of it whenever we reason about other claims associated with the same name.

Suppose in addition that $L(gamma)$ holds. Unpacking it yields a saved proposition for some $P$ and a persistent refutation of $P$. Agreement with our copy of $D(gamma)$ forces $P=L(gamma)$. The refutation of $P$ therefore contradicts the assumption that $L(gamma)$ holds. Since the saved proposition $D(gamma)$ is persistent, this reasoning establishes
$ D(gamma) tack.r always(L(gamma) => fls). $
Yet the saved proposition and this persistent refutation are precisely the resources required to establish $L(gamma)$ itself. Taking $P=L(gamma)$ as its existential witness, one copy of $D(gamma)$ supplies the saved proposition and another supplies the persistent refutation. Thus $D(gamma)$ entails both $L(gamma)$ and its refutation. No sound allocation rule can produce such a resource from the unit.

This obstacle differs from the cardinality argument of @paradox. That argument ruled out a particular construction of a resource model in which agreement ranges over the entire assertion space. The present contradiction concerns the logical interface itself. It uses persistence, immediate agreement and the putative allocation rule for arbitrary assertions depending on the fresh name.

Our construction fixes the assertion $P$ before allocating the fresh name $gamma$ and requires an exact formula for $P$. In particular, the allocation interface does not permit the diagonal choice $L(gamma)$ above. The general allocation lemma for ordinary algebra elements remains available, including its ability to choose payloads that depend on the allocated name.

== Saved propositions from exact representations <receipts>

We can build the model of @base again with one addition to the grammar. For a name $gamma$ and a subtree $c$, allow an atom describing ownership of the singleton agreement fragment $ghost(ag(c),gamma)$. The atom needs just the name and the tree. Once this enlarged type of formulas $C$ is fixed, add a component $NN fmap Agree(C)$ alongside the heap and interpret the new atom as the indicated ownership assertion. This is a choice made when constructing a model. We have no need to change the meaning of a code in an existing invariant table.

Different formulas may denote the same assertion. If two modules chose their formulas independently, even claims about the same assertion might carry incompatible codes. We fix by classical choice a formula $c_P$ denoting $P$ whenever such a formula exists. For assertions without an exact representation, we take the formula for false as a default. This semantic choice requires no algorithm for recovering formulas from assertions. We define
$ (gamma saved P) eqdef pure(den(c_P)=P) and ghost(ag(c_P),gamma). $
The pure conjunct ensures that a saved proposition can hold only if the chosen formula actually denotes the assertion, ruling out spurious matches involving the default. The equality depends only on the fixed denotation function and $P$, so we can express it by a pure leaf. The ownership conjunct is expressed by the new atom. Thus the assertion $gamma saved P$ has an exact formula for every $P$. If $P$ itself has none, the pure conjunct makes the assertion false. Its persistence follows from the fact that the agreement fragment $ag(c_P)$ is its own core.

#formal(<fig-saved>)[Ghost allocation and saved propositions. The payload $g(gamma)$ may depend on the fresh name. In #rule-name[saved-alloc] the assertion $P$ is fixed before allocation.][
  #named-rules(
    ("ghost-alloc", $forall gamma. med Valid(g(gamma))$, $tack.r upd exists gamma. med ghost(g(gamma),gamma)$),
    ("saved-alloc", $store(P,emp)$, $tack.r upd exists gamma. med gamma saved P$),
    ("saved-persist", $gamma saved P tack.r always (gamma saved P)$),
    ("saved-exact", $gamma saved P tack.r pure(store(P,emp))$),
    ("saved-agree", $(gamma saved P) sep (gamma saved Q) tack.r pure(P=Q)$),
  )
]

#prop[Saved propositions][
  The saved propositions of this model satisfy the rules in @fig-saved.
]
#proof
For #rule-name[saved-alloc], the premise $store(P,emp)$ gives an exact representation by #rule-name[rep-exact]. Our choice of $c_P$ therefore ensures $den(c_P)=P$. Applying #rule-name[ghost-alloc] with the constant payload $ag(c_P)$ gives ownership of the corresponding agreement fragment at a fresh name, establishing the other conjunct of the saved proposition.

The two conjuncts also account for #rule-name[saved-persist] and #rule-name[saved-exact]. The pure equality survives taking the core, as does the agreement fragment. The equality supplies a witness $c_P$ for exact representability of $P$.

For #rule-name[saved-agree], the two singleton fragments at $gamma$ can coexist only if $c_P=c_Q$. Their denotations are consequently equal, and the pure conjuncts identify these denotations with $P$ and $Q$, respectively. Hence $P=Q$.
#qed

The client of the two packages can now use #rule-name[saved-agree] and #rule-name[eq-subst] to turn $Q wand R$ into $P wand R$ before applying it to $P$. The producer needs to find one exact representation when allocating the name. Neither client needs to see that representation.

== Saved families of assertions <arities>

A library may want to associate a name with a whole family $P : I -> A$. For example, each index could specify a precondition for one possible input of a procedure. If all the members have exact formulas, take $k_P (i)=c_(P(i))$. We put a single $ag(k_P)$ at $gamma$ in the algebra $Agree(I -> C)$ and define
$ (gamma saved P) eqdef pure(forall i in I. med den(k_P (i)) = P(i)) and ghost(ag(k_P),gamma). $
One application of agreement identifies the functions $k_P$ and $k_Q$. The pure conjuncts yield $P(i)=den(k_P (i))=den(k_Q (i))=Q(i)$ at every $i$. Taking $I$ to be a singleton recovers the previous construction.

In @codes, an ownership leaf could carry an arbitrary element of the fixed heap algebra. That algebra was independent of the type of formulas. Here the corresponding carrier depends on $C$. An element of $Agree(I -> C)$ is a set of families of codes, represented by a predicate of type
$ (I -> C) -> "Prop". $
If we allowed such a predicate to appear in a constructor of $C$, we would place the type being defined to the left of the outer arrow. This negative occurrence violates the strict positivity condition on inductive types in Lean.

A formula for a saved family only needs to describe the singleton $ag(k)$. We can therefore represent the entire payload by its *one member* $k : I -> C$. We introduce a node with one child $k(i)$ at every position $i$ in $I$. The interpreter then constructs the singleton set $ag(k)$ from those child trees. The occurrences of $C$ are now strictly positive, even for infinite families as in @fig-bit. The resource algebra itself may still depend negatively on $C$, since its carrier is only constructed after the grammar has been defined.

== Extensible formula signatures <signature>

It would be inconvenient to change the definition of formulas with every new library. The example of $ag(k)$ suggests what a library must contribute. On the syntactic side, the library determines which kinds of nodes it needs and the positions of their children, independently of the eventual type of formulas. On the semantic side, it supplies a resource algebra parameterized by the type of codes and an interpretation that constructs a resource from a node and its children. We collect these choices in a *signature* $Sigma$.

#formal(<fig-codes>)[Formulas over a signature $Sigma$ with a resource algebra $M_Sigma(D)$ for each code type $D$.][
  *Operations, child positions and interpretation*
  $ o in Op quad quad i in Arg(o) quad quad k : Arg(o) -> D $
  $ emit_D : product_(o in Op) ((Arg(o) -> D) -> M_Sigma (D)) $
  *Formulas* $c in C_Sigma$
  $ c,c' ::= &pure(phi) med bar.v med atom(o,k) med bar.v med c and c' med bar.v med c or c' med bar.v med c sep c' med bar.v med c wand c' med bar.v med always c \
             &bar.v med (forall n. med b(n)) med bar.v med (exists n. med b(n)) med bar.v med rawinv(ns,c), \
    k : &Arg(o) -> C_Sigma, quad b : NN -> C_Sigma $
  *User resources, full resources and assertions*
  $ U_Sigma = M_Sigma (C_Sigma) quad quad R_Sigma=Res(U_Sigma,C_Sigma) $
  $ iProp_Sigma=asrt(R_Sigma) $
]

A signature (@fig-codes) specifies a collection of operations $Op$, each with a type $Arg(o)$ of child positions. An atom records an operation together with a subtree at every position prescribed by that operation. For the saved families of @arities, a single operation $o$ with $Arg(o)=I$ suffices. At any type $D$ of codes, the corresponding resource algebra is $M_Sigma (D)=Agree(I -> D)$, and the interpretation constructs a singleton agreement element by setting $emit_D (o,k)=ag(k)$. For an ordinary resource algebra $U$ that does not depend on codes, we take its elements as operations with no child positions, set $M_Sigma (D)=U$, and define $emit_D (a,k)=a$. This recovers the fixed grammar of @codes.

After constructing the trees we take $D=C_Sigma$ and combine the resulting user algebra with the same registry as before. If $j$ embeds user resources in $R_Sigma$, the clauses for ownership and invariant handles are
$ den(atom(o,k)) &= Own(j(emit_(C_Sigma) (o,k))), \
  den(rawinv(ns,c)) &= exists iota in ns^arrow.t. med handle(iota,c). $
Both read their children as data. The remaining clauses interpret the children recursively, exactly as in @representable. Quantifiers still branch over $NN$. Other fixed small index types would work as well.

Since we use $M_Sigma$ at one code type at a time, we impose no functoriality requirement on it. A library need not lift an arbitrary function $D -> D'$ to a mapping between the corresponding resource algebras, prove functor laws, or show that $emit_D$ commutes with such a mapping. Agreement provides a reason to avoid requiring mappings of this generality. A function that identifies distinct codes may send two incompatible agreement singletons to compatible ones, altering the distinctions on which the algebra relies.

== Signature composition and resource embeddings <embeddings>

A program that uses both ordinary heap ownership and saved propositions needs a single assertion space in which the resources of these libraries coexist. The libraries must nevertheless be able to define their operations and prove their resource laws without knowing every other component of the model.

We first equip each library with a finite map of named instances as in @banks, called a *bank* in the Lean development. Pairing an operation with a name $gamma$ places its emitted resource at the corresponding key in the bank. To combine libraries, we form the tagged sum of their operation types, leaving the child positions of each operation unchanged. For any fixed $D$, their combined resource algebra is the product of the constituent algebras. An operation's tag determines the component into which its emitted resource is placed, with all other components receiving their units. This also permits different libraries to use independent banks of the same algebra.

Ownership formulas must target the same global component as the resources a library allocates. In Lean, a single membership path `InG` determines both the injection $j_"op"$ of the library's operations into the global signature and the embedding $j$ of its resources into the global algebra. Including the allocated name in the operation $o$, these two mappings agree on the interpretation of every ownership node.
$ emit_D^"global" (j_"op" (o), k) = j(emit_D^"bank" (o, k)). $
The equation follows by induction on the membership path. At the bank itself, both constructions produce the same named resource. Each enclosing sum then directs the operation to precisely the component targeted by the resource embedding. Distinct membership roles keep otherwise identical banks separate.

A library also proves updates in its own algebra $X$, without access to the other components of the global algebra $Y$. The difficulty in reusing an update is that the frame can now contain resources from any of the other libraries.

We use an embedding $j : X -> Y$ together with a projection $p$ that satisfies the frame condition
$ Valid_Y (j(a) dot f) <==> Valid_Y (f) and Valid_X (a dot p(f)). $
The forward implication extracts a compatible local frame $p(f)$ from a global frame $f$, so that the original update proof in $X$ applies. The reverse implication establishes that the updated local resource, embedded back into $Y$, is compatible with the entire original frame. The induced assertion map $j_!$ preserves ownership and separating conjunction, and the corresponding update law is
$ j_!(upd P) tack.r upd (j_! P). $
@transport gives the construction, its properties and the adjunction characterizing $j_!$.

Throughout this transport, the code type $D$ stays fixed. A library parameterized by its membership path works in any larger signature containing its bank. Moving an existing handle into that model would be a different operation. The type of formulas can change, and we would have to relate the two interpretations.

We are now in a position to use the fixed-point theorems that could not help us in @paradox. We have constructed a complete lattice of assertions. Monotone operations on these assertions, or on families of them, have least and greatest fixed points. We will need both to give a semantics to specifications of programs.
