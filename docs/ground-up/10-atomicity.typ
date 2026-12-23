#import "layout.typ": *
#import "symbols.typ": *

= Logical atomicity <atomicity>
#let enc = math.upright("enc")
#let next = math.upright("next")
#let out = math.upright("out")
#let modify = instr("modify")
#let op = math.upright("op")

== Retrying on a failed comparison <atomic-vs-physical>

A failed comparison ends the worker's attempt to claim a job. An increment implemented with a compare-and-swap loop must try again. Suppose it reads $7$ from a shared counter and computes $8$. Before it can swap $7$ for $8$, two other increments raise the counter to $9$. The comparison fails, leaving $9$ in memory, so the increment tries again. If that next attempt reads $9$ and succeeds, the call returns $10$.

The client wants to count this call as a single contribution to the counter. Recording the contribution at the initial read of $7$ would log the wrong transition, yet the proof cannot hold the client's invariant open until the comparison runs. Between the read and the comparison, the scheduler may run other increments all the way to completion. Each individual instruction is physically atomic, while the increment as a whole can take arbitrarily many steps.

A logically atomic triple, in the tradition of TaDA @tada, lets a client describe the effect of the successful step even when the implementation makes many attempts. When an attempt fails, the proof must restore the client's right to try the update again and justify the recursive call that makes the next attempt. The client's protocol handles the restoration, while the recursion rule of @groups justifies the retry.

== Abortable atomic updates <updates>

Suppose the client wants the assertion $Q(m)$ when the increment returns $m$. The following *atomic update* captures what the client offers the implementation.

$ au(n. med a mapsto n, a mapsto (n+1), Q(n+1), msk, f: msf) $

Opening the update changes the mask from $msk$ to $msf$ and hands the implementation ownership of $a$ at its current value $n$. From there the implementation has two ways to close it, and both must restore $msk$. To abort, it returns $a mapsto n$ unchanged and recovers the atomic update. To commit, it returns $a mapsto (n+1)$ and receives $Q(n+1)$.

Look back at our trace with $7$ and $9$. The initial load opens the update at $n = 7$ and aborts at once, returning $a mapsto 7$ untouched. When the compare-and-swap opens the update a moment later, the client is free to supply $a mapsto 9$. Within a single opening, the abort branch insists on the *same* $n$, because letting the implementation return a cell with arbitrary contents on abort would let it alter the counter without accounting for the change. Across openings, the witness may change to reflect interference from other threads.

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

In the general form of @fig-au, $alpha(x)$ describes the state the client offers and $beta(x,y)$ describes the state the implementation must supply on commit. The witness $x$ stays in scope to the right of the bar, and the logical output $y$ is in scope in the continuation $Phi(x,y)$. For the increment, $y$ ranges over a singleton, so we omit its binder. We adopt the angle-bracket notation of Iris @linear[§3.2] while displaying both masks of the accessor @ia.

The two closing wands are joined by an additive conjunction $and$ because they share the same underlying resources. A separating conjunction would let the caller set aside the abort wand while applying the commit wand. The additive conjunction alone gives us no such split. It also says nothing about how often a particular wand can be used. A particular closing wand might itself be persistent, or the caller might have another way to prove it.

#lemma[Introducing and opening an atomic update][
  The rules #rule-name[au-intro] and #rule-name[au-open] in @fig-au hold for all masks and assertions $alpha(x)$, $beta(x,y)$ and $Phi(x,y)$.
]
#proof The recursive variable occurs only in the consequent of the abort wand. The wand is monotone in that position, and every enclosing operator preserves entailment. The premise of #rule-name[au-intro] states precisely that $R$ is a post-fixed point of the resulting operator, so coinduction yields the conclusion. Unfolding the greatest fixed point gives both directions of #rule-name[au-open]. #qed

The abort branch ensures a renewed offer of the atomic update. The commit branch promises only the chosen continuation $Phi(x,y)$. A particular continuation might itself give the caller further resources. Only the abort clause promises another attempt.

This whole construction lives in the lattice of assertions. It explains how we recover the right to try again. It has said nothing yet about the execution of the loop.

== Logically atomic triples and client proofs <triples>

The right to commit an update and the result a client wants from it are separate choices. One client of the increment may want a pure fact about the returned number, while another may want to update a ghost record of the calling thread's contribution. Quantifying over the final postcondition lets a single specification serve both.

#formal(<fig-triples>)[Logically atomic triples. The one-mask form follows Iris @linear[§3.2], while the two-mask form gives the judgment used in Noel.][
  *Iris*
  $ atomic(arrow(x). med alpha,e,v. med beta,msk) eqdef
  forall Phi. med au(arrow(x). med alpha,v. med beta,Phi(v),top without msk) wand wp e post(Phi) $
  *Noel*
  $ &atomic(x. med alpha(x),e,y. med beta(x,y) med bar.v med ret thin r(x,y),msk,inner: msf) \
    &quad "iff" quad forall Q. med au(x. med alpha(x),y. med beta(x,y),Q(r(x,y)),msk,f: msf)
       tack.r wp_msk e post(Q) $
]

In a logically atomic triple the two pairs of angle brackets delimit the abstract precondition and postcondition. In the Iris form at the top of @fig-triples, the implementation reserves $msk$, so the client's update works in the complement with inner mask $emptyset$, and the program runs at $top$. The Iris library also supports a separate return expression and private postconditions @iawp.

Noel states the triple as a judgment in the metalogic. The program starts at the outer mask $msk$, and the client supplies an atomic update whose inner mask is $msf$. Here the logical output $y$ can carry more information than the value $r(x,y)$ returned by the program. A set operation, for instance, can expose the new set to the proof while returning only a Boolean.

To apply a logically atomic triple, a client fixes $Q$ and chooses a resource $R$ that it can recover whenever an attempt aborts. It then proves the premise of #rule-name[au-intro] for a single opening, with $Phi(x,y) = Q(r(x,y))$. Coinduction takes care of subsequent openings. What $R$ looks like depends on how the client owns the abstract state.

#prop[Direct ownership][
  Suppose the Noel triple in @fig-triples holds and $msf subset.eq msk$. If $beta(x,y) tack.r Q(r(x,y))$ for every $y$ at a fixed $x$, then $alpha(x) tack.r wp_msk e post(Q)$.
]
#proof With direct ownership we take $R = alpha(x)$. Reserving the difference between the masks as in @invariants lets us offer $alpha(x)$ while retaining the means to restore $msk$. On abort we recover $R$ unchanged. On commit the premise turns the returned resource into the desired postcondition. #qed

When threads share the counter through an invariant, a client usually holds private resources alongside the invariant. Suppose each worker carries a ghost ticket that it plans to trade for evidence of a successful increment. Storing that ticket inside the shared invariant would hand it to other threads. Simply asking for the evidence in the postcondition would leave the worker without the ticket to pay for it at commit time. We keep the ticket in a private assertion $C$ through every failed attempt.

#prop[Shared ownership][
  Suppose the Noel triple in @fig-triples holds. Let $I eqdef exists z. med alpha(h(z)) sep B(z)$ and $msf=rest$, with $ns^arrow.t subset.eq msk$. If for all $z,y$ we have
  $ beta(h(z),y) sep B(z) sep C tack.r fupd(msf) (I sep Q(r(h(z),y))), $
  then $inv(I,ns) sep C tack.r wp_msk e post(Q)$.
]
#proof Take $R = inv(I,ns) sep C$. When we open the invariant with witness $z$, we offer $alpha(h(z))$ and keep $B(z)$, the closing wand, and $C$. An abort lets us rebuild $I$ with the same witness $z$, close the invariant, and return $C$ untouched. On commit the premise supplies $I$, possibly with a new witness, together with the postcondition. Closing restores the outer mask in either case. #qed

Allocating the invariant still requires a representation of $I$, as in @storage. Neither the private assertion $C$ nor the postcondition $Q$ enters the invariant table, however. We need no stored formula for either, and #rule-name[au-intro] imposes no representability requirement on $R$.

== Verifying a compare-and-swap loop <cas-loop>

We can now return to the implementation. The increment is an instance of a general loop that loads a cell, computes a replacement locally, and tries to install it with compare-and-swap. In @fig-cas, $CAS$ returns the value it observed in memory, whether or not it performed a write, and the recursive call passes the same address and operation as the original call.

#program(<fig-cas>, ```text
modify(a, op) =
    old := load(a)
    (new, result) := op(old)
    seen := CAS(a, old, new)
    if seen = old then return result else modify(a, op)
```, [A compare-and-swap loop performing a read, a local computation, and a conditional write.])

Let $enc(x)$ encode the abstract state $x$ as a machine value, and suppose the pure function $op$ computes a replacement value and a return value satisfying

$ op(enc(x)) = (enc(next(x)), out(x)) $

for every $x$. The program sees only the encoded value in memory. In particular, we never assume that $enc$ is injective.

#theorem[One abstract transition][
  Suppose the call in @fig-cas steps to the indicated body and $op$ satisfies the equation above. Then the loop satisfies the following triple, with the singleton output binder omitted.
  $ atomic(x. med a mapsto enc(x),modify(a,op),a mapsto enc(next(x)) med bar.v med ret thin out(x),msk,inner: msf). $
]
#proof Fix $Q$ and write $U$ for the client's atomic update with continuation $Q(out(x))$. We apply the recursive rule of @groups with precondition $U$ and postcondition $Q$. The physical step from the call to the loop body justifies that rule, leaving us to verify the body under the proposed contract.

*The read.* Opening $U$ around the load yields $a mapsto enc(x_0)$ for some $x_0$. Because the load leaves the cell unchanged, we abort the opening and recover $U$. We keep the sampled value $o = enc(x_0)$ in a local variable. Ownership of the cell is now gone, so we can no longer assume the cell still holds $o$.

*The comparison.* A fresh opening of $U$ around $CAS$ yields $a mapsto enc(x)$ for some current abstract state $x$. If $enc(x) != o$, the comparison leaves the cell unchanged, and aborting returns the very assertion $U$ needed to apply the pending specification to the recursive call.

If $enc(x) = o$, the instruction writes the first projection of $op(o)$. By the equation at $x$, that value is $enc(next(x))$, so we commit with the updated cell and obtain $Q(out(x))$. The same equation identifies the second projection of $op(o)$ with $out(x)$, justifying the return. #qed

It is worth asking why we used the equation at $x$. Other threads might have changed the cell and changed it back between the load and the comparison. Even two distinct abstract states might share an encoding. Success tells us that $enc(x)=o$, which is enough to use the equation at the current state. We never have to infer $x=x_0$.

The failed comparison is where the two coinductive arguments meet. Coinduction on the atomic update explains how the implementation gets $U$ back after an abort. Coinduction on program execution explains why it may spend $U$ on a recursive call. The load and the comparison both have total specifications. The loop has only a partial one, since a competing thread may win every race.

== Client guarantees for a counter and a stack <clients>

The main thread may return while a child is still running. In each of the following programs it is the order of the successful changes that constrains the main thread's result.

*The counter.* Two threads each increment a fresh counter once, starting at $0$. The main thread does not join the child. The invariant relates the physical count $n$ to two entries $x$ and $y$ in a ghost map, one per thread. Each entry is either $0$ or $1$, and $n=x+y$.

Each thread holds a ticket for its own entry, initially $0$. This ticket serves as the private assertion $C$ in the shared ownership rule. An abort returns the ticket for the next attempt. At commit, the ticket establishes that the thread's entry is still $0$, and the invariant bounds the other entry by $1$. Setting the thread's entry to $1$ therefore makes the new count $n+1$ either $1$ or $2$. If the main thread returns, it returns the count at its own commit, even if the child has since incremented the counter.

*The stack.* A child pushes a value $v$ while the parent thread pops from the same initially empty stack, again without a join. The abstract state is a list, and the invariant quantifies over a length $n$, taking $h(n)$ in the shared ownership rule to be the list of $n$ copies of $v$. At commit, the parent learns whether the list was empty or had at least one copy of $v$. If the pop returns, it returns $unit$ on an empty list and $[v]$ otherwise.

The stack compares an entire immutable list as a single machine value, so its proof leaves pointer reuse and safe reclamation open. Both client theorems establish safety and constrain the return value of the main thread, whereas linearizability in the sense of Herlihy and Wing @lin relates whole execution histories to legal sequential histories respecting real-time order. Establishing that relation would take a further argument.

Both programs run under a HeapLang code table that assigns label $5$ to increment, label $6$ to push, and label $7$ to pop, delegating all remaining labels to a parameter. The stack uses only the physical heap bank, while the counter adds a second bank for the ghost map indexed by the two worker identities. Both proofs work from arbitrary initial finite heaps.
