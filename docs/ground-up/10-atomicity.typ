#import "layout.typ": *
#import "symbols.typ": *

= Logical atomicity <atomicity>
#let enc = math.upright("enc")
#let next = math.upright("next")
#let out = math.upright("out")
#let modify = instr("modify")
#let op = math.upright("op")

== Retrying on a failed comparison <atomic-vs-physical>

A failed compare-and-swap leaves two problems for the proof. The thread must recover the resources for another attempt. It must also have the right to invoke its own contract again. The first problem calls for coinduction on an assertion, the second for coinduction on program execution.

A thread incrementing a shared counter reads $7$ and computes $8$. Before it can swap $7$ for $8$, two other increments raise the counter to $9$. The comparison fails, leaving $9$ in memory. On its next attempt the thread reads $9$, swaps $9$ for $10$ and returns $10$.

The client wants to count this call as one contribution. Recording it at the first read would count the wrong transition. Keeping the client's invariant open from the load until the comparison would prevent the other threads from using it in the meantime. Each instruction is physically atomic, yet the increment can take arbitrarily many steps.

A *logically atomic triple*, in the tradition of TaDA @tada, specifies the effect of the one step at which the operation commits. The client offers a resource $U$ that the implementation can recover after an abort. The rule of @groups lets the implementation spend it on the next call.

== Abortable atomic updates <updates>

For a client seeking $Q(m)$ when the increment returns $m$, the offer is the following *atomic update*,
$ U eqdef au(n. med a mapsto n, a mapsto (n+1), Q(n+1), msk, f: msf). $
Opening $U$ changes the mask from $msk$ to $msf$ and gives the implementation $a mapsto n$ for some $n$. Either way of closing must restore $msk$. An *abort* returns $a mapsto n$ unchanged and recovers $U$. A *commit* supplies $a mapsto (n+1)$ and receives $Q(n+1)$.

In our trace, the first load opens at $7$ and aborts. The failed comparison opens at $9$ and aborts. The second load also opens at $9$ and aborts. Only the successful comparison returns $a mapsto 10$ and commits, yielding $Q(10)$. The witness can change between openings. Within one opening, allowing an abort to return a different $n$ would let the implementation change the counter without accounting for the change.

#formal(<fig-au>)[Abortable atomic updates. In #rule-name[au-intro], an abort restores $R$. In #rule-name[au-open], a new opening may supply a fresh witness $x'$.][
  *Atomic update*
  $ &au(x. med alpha(x),y. med beta(x,y),Phi(x,y),msk,f: msf) eqdef \
    &quad nu R. med fupd(msk,msf) exists x. med alpha(x) sep \
    &quad quad ((alpha(x) wand fupd(msf,msk) R) and \
    &quad quad (forall y. med beta(x,y) wand fupd(msf,msk) Phi(x,y))) $
  #named-rules(
    ("au-intro",
      $ &R tack.r fupd(msk,msf) exists x. med alpha(x) sep \
        &quad ((alpha(x) wand fupd(msf,msk) R) and \
        &quad (forall y. med beta(x,y) wand fupd(msf,msk) Phi(x,y))) $,
      $R tack.r au(x. med alpha(x),y. med beta(x,y),Phi(x,y),msk,f: msf)$),
    ("au-open",
      $ &au(x. med alpha(x),y. med beta(x,y),Phi(x,y),msk,f: msf) both \
        &quad fupd(msk,msf) exists x. med alpha(x) sep \
        &quad ((alpha(x) wand fupd(msf,msk) au(x'. med alpha(x'),y'. med beta(x',y'),Phi(x',y'),msk,f: msf)) and \
        &quad (forall y. med beta(x,y) wand fupd(msf,msk) Phi(x,y))) $),
  )
]

In @fig-au, the client supplies $alpha(x)$ and the implementation owes $beta(x,y)$ on commit. The input $x$ stays in scope to the right of the bar. The continuation $Phi(x,y)$ also sees the logical output $y$. For the increment $y$ ranges over a singleton and we omit its binder. We adopt the angle brackets of Iris @linear[§3.2], displaying both masks of the accessor @ia.

Both Iris @ia and Noel define the atomic update as a greatest fixed point in the lattice of assertions. The recursive occurrence lies in the result of the abort wand.

The two closing wands share the same resources through additive conjunction $and$. With separating conjunction a caller could set aside the abort wand while applying the commit wand. The additive rule offers no such split. It guarantees a fresh $U$ only on abort. It cannot enforce uniqueness for arbitrary assertions, since a particular wand might be persistent or a particular continuation might supply $U$ again.

#lemma[Introducing and opening an atomic update][
  The rules #rule-name[au-intro] and #rule-name[au-open] in @fig-au hold for all masks and assertions $alpha(x)$, $beta(x,y)$ and $Phi(x,y)$.
]
#proof The abort wand is monotone in its consequent, and the enclosing operators preserve entailment. The premise of #rule-name[au-intro] says exactly that $R$ is a post-fixed point. Coinduction gives the conclusion. Unfolding the greatest fixed point gives both directions of #rule-name[au-open]. #qed

So far the proof has not mentioned a program step.

== Logically atomic triples and client proofs <triples>

One client may want a pure fact about the number returned by an increment. Another may want to record its own contribution in ghost state. Quantifying over the final postcondition lets one contract serve both.

In @fig-triples the two pairs of angle brackets delimit the abstract precondition and postcondition. The Iris triple at the top is an assertion built with a wand. The implementation reserves $msk$, so the client's update uses its complement with inner mask $emptyset$, and the program runs at $top$. The Iris library also supports a separate return expression and private postconditions @iawp.

In Noel, the program starts at the outer mask $msk$ and the client supplies an update with inner mask $msf$. The logical output $y$ can reveal more than the result $r(x,y)$. An operation on a set might expose the new set to the proof while returning only a Boolean.

The distinction between $wand$ and $tack.r$ matters here. Noel's atomic update is an assertion that can occur under logical connectives. Its atomic triple is a proposition in the metalogic. Putting that triple under a box or using it as an invariant body would first require an internal version of the judgment.

#formal(<fig-triples>)[Logically atomic triples. The one-mask form follows Iris @linear[§3.2], while the two-mask form gives the judgment used in Noel.][
  *Iris*
  $ atomic(arrow(x). med alpha,e,v. med beta,msk) eqdef
  forall Phi. med au(arrow(x). med alpha,v. med beta,Phi(v),top without msk) wand wp e post(Phi) $
  *Noel*
  $ &atomic(x. med alpha(x),e,y. med beta(x,y) med bar.v med ret thin r(x,y),msk,inner: msf) \
    &quad "iff" quad forall Q. med au(x. med alpha(x),y. med beta(x,y),Q(r(x,y)),msk,f: msf)
       tack.r wp_msk e post(Q) $
]

A client fixes $Q$ and chooses an assertion $R$ that it can recover after an abort. Proving the premise of #rule-name[au-intro] for one opening, with $Phi(x,y)=Q(r(x,y))$, suffices for all subsequent openings.

#prop[Direct ownership][
  Suppose the Noel triple in @fig-triples holds and $msf subset.eq msk$. If $beta(x,y) tack.r Q(r(x,y))$ for every $y$ at a fixed $x$, then $alpha(x) tack.r wp_msk e post(Q)$.
]
#proof With direct ownership we take $R = alpha(x)$. Reserving the difference between the masks as in @invariants lets us offer $alpha(x)$ while retaining the means to restore $msk$. On abort we recover $R$ unchanged. On commit the premise turns the returned resource into the desired postcondition. #qed

In a shared counter, a worker may hold a private ticket that it will exchange for evidence of its contribution. A ticket kept in the shared invariant would be available to other threads. Keeping it in a separate assertion $C$ lets the worker carry it across every failed attempt. The following rule splits the invariant body into the resource offered to the operation and a remainder $B(z)$ held back for closing.

#prop[Shared ownership][
  Suppose the Noel triple in @fig-triples holds. Let $I eqdef exists z. med alpha(h(z)) sep B(z)$ and $msf=rest$, with $ns^arrow.t subset.eq msk$. If for all $z,y$ we have
  $ beta(h(z),y) sep B(z) sep C tack.r fupd(msf) (I sep Q(r(h(z),y))), $
  then $inv(I,ns) sep C tack.r wp_msk e post(Q)$.
]
#proof Take $R = inv(I,ns) sep C$. When we open the invariant with witness $z$, we offer $alpha(h(z))$ and keep $B(z)$, the closing wand, and $C$. An abort lets us rebuild $I$ with the same witness $z$, close the invariant, and return $C$ untouched. On commit the premise supplies $I$, possibly with a new witness, together with the postcondition. Closing restores the outer mask in either case. #qed

Allocating the invariant requires a representation of $I$ as in @storage. The client need never encode $C$ or $Q$, and #rule-name[au-intro] imposes no representability requirement on $R$.

== Verifying a compare-and-swap loop <cas-loop>

The loop in @fig-cas generalizes the increment. It loads a cell, computes a replacement and a result locally, and tries to install the replacement. The $CAS$ instruction returns the value it observed, including on failure.

Let $enc(x)$ encode the abstract state $x$ as a machine value, and suppose the pure function $op$ computes a replacement value and a return value satisfying
$ op(enc(x)) = (enc(next(x)), out(x)) $
for every $x$. The program sees only the encoded value in memory, and we never assume that $enc$ is injective.

#program(<fig-cas>, ```text
modify(a, op) =
    old := load(a)
    (new, result) := op(old)
    seen := CAS(a, old, new)
    if seen = old then return result else modify(a, op)
```, [A compare-and-swap loop performing a read, a local computation, and a conditional write.])

#theorem[One abstract transition][
  Suppose the call in @fig-cas takes a unique state-preserving step to the indicated body without spawning children and $op$ satisfies the equation above. Then the loop satisfies the following triple, with the singleton output binder omitted.
  $ atomic(x. med a mapsto enc(x),modify(a,op),a mapsto enc(next(x)) med bar.v med ret thin out(x),msk,inner: msf). $
]
#proof Fix $Q$ and write $U$ for the client's atomic update with continuation $Q(out(x))$. Propose a recursive contract with precondition $U$ and postcondition $Q$. The unique call step into the body supplies the physical transition of @groups. We must verify the body under that contract.

*The read.* Opening $U$ around the load yields $a mapsto enc(x_0)$ for some $x_0$. The proof returns the cell untouched and aborts, recovering $U$. The program keeps the sampled value $o$ in a local variable. The proof can forget $x_0$ altogether. In fact the Lean rule for the load promises only to return $U$.

*The comparison.* A fresh opening of $U$ around $CAS$ yields $a mapsto enc(x)$ for the current witness $x$. If $enc(x) != o$, the comparison leaves the cell unchanged. Aborting returns $U$, exactly the precondition of the pending recursive call.

If $enc(x) = o$, the instruction writes the first projection of $op(o)$. By the equation at $x$, that value is $enc(next(x))$, so the comparison commits with the updated cell and obtains $Q(out(x))$. The same equation identifies the second projection of $op(o)$ with $out(x)$, justifying the return. #qed

Only the equation at the current witness $x$ matters. Other threads might have changed the cell and changed it back. Even without interference, distinct states could share an encoding. Success establishes $enc(x)=o$, which suffices without any inference that $x=x_0$.

Coinduction on the atomic update explains how the implementation gets $U$ back after an abort. Coinduction on program execution explains why it may spend $U$ on a recursive call. The load and comparison both have total specifications. The loop has only a partial one, since a competitor may win every race.

== Client guarantees for a counter and a stack <clients>

The two clients below start from arbitrary finite heaps. Neither parent joins its child. The order of successful commits constrains the parent's result, even if the child has yet to return.

*The counter.* Two threads each increment a fresh counter initially set to $0$. The invariant relates the physical count $n$ to entries $x$ and $y$ in a ghost map, one per thread. Each entry is $0$ or $1$, and $n=x+y$.

Each thread holds a ticket for its own entry, initially $0$. The ticket is the private resource $C$ of the shared ownership rule. An abort returns it. At commit it establishes that this thread's entry is still $0$, and the invariant bounds the other entry by $1$. Setting the committing thread's entry to $1$ makes the new count $n+1$ either $1$ or $2$. If the main thread returns, it reports the count at its own commit, even if the child increments the counter between that commit and the parent's return.

*The stack.* A child pushes $v$ while the parent pops from an initially empty stack. Here the proof needs only the heap bank and sets $C=emp$. Its invariant quantifies over a length $n$ and takes $h(n)$ in the shared ownership rule to be the list of $n$ copies of $v$, with $B(n)=emp$. At commit the parent learns whether the list is empty, so if the pop returns it yields $unit$ for an empty list and $[v]$ otherwise.

The stack compares an entire immutable list as one machine value. The proof leaves pointer reuse and safe reclamation open. Both client theorems establish safety and constrain the main thread's result. Linearizability in the sense of Herlihy and Wing @lin relates concurrent histories, accounting for pending calls, to legal sequential histories respecting real-time order. Establishing that relation would take a further argument.
