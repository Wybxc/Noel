#import "layout.typ": *
#import "symbols.typ": *

= Logical atomicity <atomicity>
#let enc = math.upright("enc")
#let next = math.upright("next")
#let out = math.upright("out")
#let modify = instr("modify")
#let op = math.upright("op")

== Why physical atomicity is insufficient <atomic-vs-physical>

Consider an increment that returns the new value. It reads $7$, computes $8$ and executes a compare-and-swap. Another thread may have changed the cell to $9$. In that case the instruction leaves $9$ in memory, and our increment starts over. We cannot give the first read the abstract effect of changing $7$ to $8$. We also cannot keep a client's invariant open from the read to the compare-and-swap. Between the two instructions the scheduler may run the entire competing increment.

TaDA @tada introduced abstract atomic triples for specifying a multi-step operation by an atomic change of abstract state. In our example the client needs the right to choose a condition on the *successful* transition. For example, it might record that this thread has contributed one increment. The implementation must have access to that right on every attempt. The proof must account for exactly one expenditure on the path that returns.

== Abortable atomic updates <updates>

#formal[An abortable update and a logically atomic specification. The two masks belong to the client’s update, in the order in which it changes them on opening.][
  *Atomic update*
  $ &au(x. med alpha(x),y. med beta(x,y),Phi(x,y),msk,f: msf) eqdef \
    &quad nu R. med fupd(msk,msf) exists x. med alpha(x) sep \
    &quad quad ((alpha(x) wand fupd(msf,msk) R) and \
    &quad quad (forall y. med beta(x,y) wand fupd(msf,msk) Phi(x,y))) $
  *Logically atomic triple*
  $ &atomic(x. med alpha(x),e,y. med beta(x,y) med bar.v med ret thin r(x,y),msk,inner: msf) \
    &quad "iff" quad forall Q. med au(x. med alpha(x),y. med beta(x,y),Q(r(x,y)),msk,f: msf)
       tack.r wp_msk e post(Q) $
] <fig-au>

Read the upper half of @fig-au as two ways of closing an opening. We use the angle brackets of Iris @linear[§3.2] and display both masks of the accessor @ia. The client supplies $alpha(x)$ for a state $x$ chosen at the time of opening. The binder for $x$ extends across the bar, and the binder for $y$ extends to the continuation.

*Abort.* Return the very same $alpha(x)$ and recover the update. An abort accepting a fresh state $x'$ would allow a caller to change the client's state while reporting an abort.

*Commit.* Choose $y$, deliver $beta(x,y)$ and receive $Phi(x,y)$. The arrow inside the brackets separates these last two assertions. The two closing wands are joined by additive conjunction. They draw on the same resource, so choosing one spends the right to use the other. With a separating conjunction a caller could retain the abort wand after committing.

#lemma[Introducing and opening an update][
  To obtain the update from $R$, it suffices to prove the body of the greatest fixed point from $R$, returning $R$ on abort. Opening an update gives that same body with the update itself returned on abort.
]
#proof Only the result of the abort wand mentions the recursive argument. The wand is monotone there and every enclosing operator preserves entailment. The introduction rule is coinduction. Opening follows from the fixed-point equation. #qed

For example, the update needed by the increment is
$ au(n. med a mapsto n, a mapsto (n+1), Q(n+1), msk, f: msf). $
Here $y$ ranges over a singleton, so the binder disappears. Opening at $n=7$ gives $a mapsto 7$. If we immediately hand $a mapsto 7$ back, the next opening is free to yield $a mapsto 9$. Returning $a mapsto 10$ at that second opening gives $Q(10)$. The first opening left us no way to demand $Q(8)$.

== Logically atomic specifications <triples>

A logically atomic triple puts the *program* between two pairs of brackets. With a vector of inputs and the return value as output, the single-mask convention in Iris @linear[§3.2] gives
$ atomic(arrow(x). med alpha,e,v. med beta,msk) eqdef
  forall Phi. med au(arrow(x). med alpha,v. med beta,Phi(v),top without msk) wand wp e post(Phi). $

On the left, $msk$ is reserved for the implementation. The client's update on the right can use the complement. Its inner mask is $emptyset$ and the program runs at $top$. The Iris library also supports a separate return expression and private postconditions @iawp.

The lower half of @fig-au states Noel's triple as a judgment in the metalogic. The program starts at the outer mask. The abstract output $y$ can differ from the physical result $r(x,y)$. For instance a method that modifies a set could expose the new set to its proof while returning a Boolean.

The client fixes $Q$ before applying the triple. To use resource $R$, prove one opening from $R$. On abort recover $R$. On commit arrange to receive $Q(r(x,y))$. The preceding lemma supplies the whole update. In particular the client never has to construct a recursive assertion. Two applications explain why it is useful to leave $R$ arbitrary.

#prop[Direct ownership][
  Suppose $msf subset.eq msk$. Given the triple and $beta(x,y) tack.r Q(r(x,y))$ for every $y$, we have $alpha(x) tack.r wp_msk e post(Q)$.
]
#proof Choose $R=alpha(x)$. Reserve the difference between the masks (@invariants) and exhibit $x$. The reserve restores $msk$ with whatever resource is handed back. On abort that resource is exactly $R$. On commit the premise turns it into the requested postcondition. #qed

#prop[Shared ownership][
  Put $I eqdef exists z. med alpha(h(z)) sep B(z)$ and $msf = rest$, with $ns^arrow.t subset.eq msk$. Suppose for all $z,y$ we can establish
  $ beta(h(z),y) sep B(z) sep C tack.r fupd(msf) (I sep Q(r(h(z),y))). $
  Then $inv(I,ns) sep C tack.r wp_msk e post(Q)$.
]
#proof Use $R=inv(I,ns) sep C$. Open the invariant, disclose $x=h(z)$, and retain $B(z)$, the closing wand and $C$. Abort reconstructs $I$ at the old witness and returns $C$ untouched. Commit uses the premise, possibly changing the witness, and closes with the new $I$. In either case closing restores the outer mask. #qed

The representation requirement falls on $I$ when allocating the invariant. The private $C$, the final $Q$ and the general retry resource in the introduction rule require no code.

Consider a client with a single-use ghost ticket. During a failed attempt it is still owed the ticket, even if the invariant is already closed again. In the shared rule one places the ticket in $C$. Putting it in the postcondition alone would leave no argument for where it came from. Putting it in $I$ would give the other threads access to it.

== The generic compare-and-swap loop <cas-loop>

Let $a$ contain an encoded state. A pure function $op$ computes both the replacement and the result. For every abstract input $x$, assume
$ op(enc(x)) = (enc(next(x)), out(x)). $
The instruction $CAS$ returns the value it saw, even on failure. In @fig-cas the recursive call captures the same address and operation.
#program(```text
modify(a, op) =
    old := load(a)
    (new, result) := op(old)
    seen := CAS(a, old, new)
    if seen = old then return result else modify(a, op)
```, [A read, a local computation and a conditional write.]) <fig-cas>
#theorem[One abstract transition][
  Under the code equation above, the loop has the following specification, where the unique auxiliary output is suppressed.
  $ atomic(x. med a mapsto enc(x),modify(a,op),a mapsto enc(next(x)) med bar.v med ret thin out(x),msk,inner: msf). $
]
#proof Fix $Q$. Write $U$ for the client's update, with continuation $Q(out(x))$. Use the recursive entry rule of @recursion with precondition $U$ and postcondition $Q$. A physical call step takes us into the body.

*Read.* Open $U$ around the load. It gives a cell at some $enc(x_0)$. The load leaves that cell unchanged. Abort and carry $U$ forward. We retain a local value $o$, the sample, with no assertion about the current contents of $a$.

*Compare.* Open $U$ afresh around the compare-and-swap. Let $x$ be the witness now supplied. If $enc(x) != o$, the cell remains $a mapsto enc(x)$. Abort. The test fails and the entry hypothesis consumes the recovered $U$. If $enc(x)=o$, the instruction writes $enc(next(x))$. Commit with the resulting cell, obtain $Q(out(x))$, and return the second projection of $op(o)$. The equation identifies that projection with $out(x)$. #qed

This proof never infers $x=x_0$. Even a change away from and back to the sampled value is harmless here. It suffices for the operation equation to hold at the witness supplied for the successful instruction. Physical atomicity is used twice, for the two primitive instructions. Each admits a total specification. The recursive loop has only the partial one.

== What clients can conclude <clients>

A counter client allocates a ghost entry for each of two workers. A worker changes its contribution from zero to one at commit. Abort must return its unspent fragment. The main thread can observe either $1$ or $2$, since it does not join its sibling. A stack client races one push against one pop. The pop returns empty or a singleton containing the pushed value. Its invariant can quantify over a length $n$ and use the list of $n$ copies of this value as $h(n)$.

The stack compares entire immutable lists stored as single values. Pointer reuse and safe reclamation are outside this argument. Linearizability in the sense of Herlihy and Wing @lin compares histories with legal sequential histories that respect real-time order. The client theorems here establish safety for those programs. Inferring history refinement would require a further argument. Completion by a given thread is also a separate question. The update can be aborted repeatedly by logical coinduction. Repeating the code requires the separate physical entry argument. The triple itself concludes a closed $wp$.
