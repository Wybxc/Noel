#import "layout.typ": *
#import "symbols.typ": *

= Open weakest preconditions for recursive callbacks <recursion>
#let xs = $arrow(x)$

To copy a tree we can copy each of its children and collect the results into a new node. Suppose a library already implements the traversal of the children, taking as its argument a procedure to apply to each of them. We can implement the tree copier by passing the copy procedure itself as that argument. The machine takes just one step to enter the body,
$ (copy(node(xs)),sigma) step (mapop(copy,xs),sigma,[]), $
where $xs$ is a finite list of trees. On a nonempty list the traversal invokes $copy$ again.

The program is a familiar example of structural recursion. The interesting part of the proof is the division of labor between the library and its client. The library author knows when the traversal invokes its callback and can reason about the callback solely through its contract. The client knows what the callback computes and sees only the specification of the traversal.

== The traversal library and its callback contract <traversal>

Suppose the callback $f$ computes a mathematical function $g$ on trees. We allow the callback to use a resource $R$ as long as it returns that resource to its caller. A natural specification of the traversal is
$ &(forall x. med triple(R,f(x),y. med pure(y=g(x)) sep R)) sep R \
  &quad tack.r wp mapop(f,xs) post(t. med pure(t=node(upright("map")(g,xs))) sep R). $
Here $mapop$ denotes the traversal program and $upright("map")$ is mathematical list mapping. Each triple in the family is reusable, and #rule-name[box-forall] lets the traversal retain the entire family. It may call the function on any tree. The client supplies just one copy of $R$, which the traversal passes from one call to the next.

The library author can establish this theorem by induction on the list of children. On an empty list, the traversal returns an empty node and leaves $R$ intact. On a nonempty list, it uses the callback contract on the first child, obtaining the transformed child together with $R$. The induction hypothesis then justifies the traversal of the remaining children using the returned resource. Combining their transformed values with the first result gives the node described by the postcondition. This proof depends only on the contract of $f$, making the theorem applicable to any callback that meets that contract.

For the client, take $f=copy$ and $g$ to be the identity function. The postcondition of the traversal then describes exactly the tree that we seek to return, since mapping the identity over $xs$ leaves the list unchanged. To obtain this conclusion, however, we must supply the specification
$ R tack.r wp copy(x) post(y. med pure(y=x) sep R) $
for *every* tree $x$. This is the theorem we set out to prove.

Structural induction on the input tree would justify the callback on each of its children, but this is not enough to instantiate the library theorem as stated. Its premise quantifies over all trees, without restricting the callback's arguments to members of $xs$. Even when verifying the copy of a leaf, we would have to supply the specification for every tree to use the theorem on the empty list. We could address this problem by proving a stronger traversal theorem that requires the callback contract only on members of $xs$. Alternatively, we could unfold the library's implementation and identify the arguments of its calls directly.

We would like to keep the unrestricted callback contract and the original division of labor. To do so, we need a way for the client to meet that contract provisionally.

== Weakest preconditions under assumptions <hypotheses>

Consider the proof just after taking the step into $mapop$. Let $B$ be the family containing the proposed specification of $copy$ at every input, and make these specifications available as hypotheses while verifying the body. We can express the contract available for a call on an arbitrary tree $x$ as
$ R tack.r wp^B copy(x) post(y. med pure(y=x) sep R). $
The superscript records the fact that we are reasoning under $B$. We must still justify the use of $B$ itself.

More generally, let $hyps$ assign an assertion to each query $q=(msk,e,Phi)$ of @transformer. The assertion $hyps(q)$ states what the caller must supply to use a proposed specification at $q$. When there is no such hypothesis, it is $fls$. For instance, the family $B$ for the copier supplies $R$ at every query for a call to $copy$ with the proposed postcondition.

#formal(<fig-open-rules>)[Rules for open partial correctness. Write $q=(msk,e,Phi)$. The same $hyps$ occurs throughout each rule, and $K$ is an evaluation context.][
  #named-rules(
    [*Hypotheses and completed proofs*],
    ("open-assume", $hyps(q) tack.r wp_msk^hyps e post(Phi)$),
    ("open-known", $wp_msk e post(Phi) tack.r wp_msk^hyps e post(Phi)$),
    [*Updates, sequencing and steps*],
    ("open-update", $fupd(msk) (wp_msk^hyps e post(Phi)) tack.r wp_msk^hyps e post(Phi)$),
    ("open-cut", $wp_msk^hyps a post(Psi) sep
      (forall v. med Psi(v) wand wp_msk^hyps K[v] post(Phi))
      tack.r wp_msk^hyps K[a] post(Phi)$),
    ("open-step", $F(wp^hyps)(q) tack.r wp_msk^hyps e post(Phi)$),
    [*Derived rules*],
    ("open-return", $Phi(v) tack.r wp_msk^hyps v post(Phi)$),
    ("open-wand", $wp_msk^hyps e post(Phi) sep (forall v. med Phi(v) wand Psi(v))
      tack.r wp_msk^hyps e post(Psi)$),
    ("open-frame", $wp_msk^hyps e post(Phi) sep R tack.r wp_msk^hyps e post(v. med Phi(v) sep R)$),
  )
]

The *open weakest precondition* $wp_msk^hyps e post(Phi)$ admits the rules in @fig-open-rules. By #rule-name[open-assume] we can use the proposed specification if we have its precondition. By #rule-name[open-known] we can also use any completed proof. The environment $hyps$ is a parameter of the judgment. It changes neither the machine nor the resources we hold. We construct this judgment in @closure and prove in @groups that $wp_msk^bot e post(Phi) both wp_msk e post(Phi)$, where $bot$ denotes the empty family.

Consider what #rule-name[open-known] gives us for the traversal theorem. We can take a proof of the library's *conclusion* and use it under $B$. What we have in hand is an open proof of the *premise*. To supply that premise we would need the opposite implication, from $wp^B$ to $wp$. In logical terms the callback specification occurs negatively. Allowing this reversal would let us add a specification to the hypotheses and immediately conclude that it holds.

== Specifications with a shared hypothesis environment

#formal(<fig-map>)[The traversal theorem and its use in the tree copier. Under $B$, each terminating call to $copy$ returns its input tree and restores $R$.][
  *Library theorem for arbitrary $hyps,f,g,R,xs$*
  $ &(forall x. med always (R wand wp^hyps f(x) post(y. med pure(y=g(x)) sep R))) sep R \
    &quad tack.r wp^hyps mapop(f,xs) post(t. med pure(t=node(upright("map")(g,xs))) sep R) $
  *Client with $hyps=B$, $f=copy$ and $g$ the identity*
  $ R tack.r wp^B mapop(copy,xs) post(y. med pure(y=node(xs)) sep R) $
]

Look back at the library proof by induction on the list. The library never needed to unfold the callback's weakest precondition. It used the supplied contract to justify the call, then sequenced the remaining traversal using the returned resource. Rule #rule-name[open-cut] permits exactly this use of a continuation, even when it carries resources. We can therefore carry out the same induction with an arbitrary hypothesis environment $hyps$ fixed throughout the proof. The resulting theorem in @fig-map quantifies over this environment outside the entire specification.

For the recursive client, we instantiate the library theorem with $hyps=B$. At each $x$, #rule-name[open-assume] gives the proposed entailment with precondition $R$. By #rule-name[wand-intro] the corresponding wand holds at $emp$. We can therefore box it, then generalize over $x$ and supply the entire family to the library alongside the untouched resource $R$. The theorem then yields the desired open judgment for the body of $copy$. An ordinary client of the same library can choose $hyps=bot$.

The Lean development checks the client without importing the implementation of the traversal. A single implicit argument to the library theorem supplies the environment, including within the callback predicate. The entire application in the proof of the body is #box[`map_spec Expr.copy id R xs`].

We have now verified the body of $copy$ on every tree, assuming that $copy$ satisfies its specification on every tree. Taken alone, this reasoning would be circular. The library proof, however, has left one fact about $copy$ unused. Entering its body takes a step of the machine.
