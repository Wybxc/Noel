#import "layout.typ": *
#import "symbols.typ": *

= Logical atomicity <atomicity>
#let enc = math.upright("enc")
#let next = math.upright("next")
#let out = math.upright("out")
#let modify = instr("modify")
#let op = math.upright("op")

== One abstract change across several instructions <atomic-vs-physical>

An increment reads $7$ from a shared counter and computes $8$. By the time it tries to replace $7$ with $8$, another thread has raised the counter to $9$. The comparison fails, leaving $9$ in memory. If the next attempt succeeds, the increment will return $10$.

The client wants to count this call as a single contribution to the counter. Counting it at the first read would give the wrong answer, yet we cannot keep the client's invariant open until the comparison. Between the read and the comparison the scheduler can run another increment to completion. Each instruction is physically atomic, but the increment as a whole can take arbitrarily many steps.

An abstract atomic triple, in the tradition of TaDA @tada, lets a client specify the effect of a successful attempt even when the implementation may have to try again. The proof has two obligations on failure. It must restore the client's right to participate in the update, and it must justify running the code again. We begin with the client's side of the argument.

== Abortable atomic updates <updates>

Suppose the client wants the assertion $Q(m)$ when the increment returns $m$. The following *atomic update* describes what the client offers the implementation.
$ au(n. med a mapsto n, a mapsto (n+1), Q(n+1), msk, f: msf) $
Opening the update changes the mask from $msk$ to $msf$ and gives the implementation ownership of $a$ at its current value $n$. To abort, the implementation returns $a mapsto n$ unchanged and recovers the atomic update. To commit, it returns $a mapsto (n+1)$ and receives $Q(n+1)$. Either way it must restore $msk$.

In the example the load opens the update at $7$ and immediately aborts. When the comparison opens it again, the client can supply $a mapsto 9$. This explains why the abort rule refers to the *same* $n$ within an opening, yet a later opening may use a different one. Allowing the implementation to return a cell with arbitrary contents on abort would let it change the counter without accounting for the change. Requiring all openings to agree on $n$ would rule out interference.

#formal(<fig-au>)[Abortable atomic updates. In #rule-name[au-intro] an abort restores $R$. In #rule-name[au-open] the next opening may supply a fresh witness $x'$.][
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

In the general form of @fig-au, $alpha(x)$ describes the state offered by the client and $beta(x,y)$ describes what the implementation must supply on commit. The witness $x$ is in scope to the right of the bar, and $y$ is in scope in the continuation $Phi(x,y)$. In the increment example $y$ ranges over a singleton, so we omit its binder. We follow the angle-bracket notation of Iris @linear[§3.2] and display both masks of the accessor @ia.

The two closing wands share the same resources. This is what the additive conjunction $and$ expresses. With a separating conjunction, a caller could set aside the abort wand as a separate resource while using the commit wand. The additive conjunction gives no such guarantee. Nor does it imply that every particular closing wand can be used only once. A wand might itself be persistent, or the caller might have other means of proving it.

#lemma[Introducing and opening an atomic update][
  The rules #rule-name[au-intro] and #rule-name[au-open] in @fig-au hold for all masks and assertions $alpha(x)$, $beta(x,y)$ and $Phi(x,y)$.
]
#proof The recursive argument occurs only in the consequent of the abort wand. The wand is monotone in that position, and all the enclosing operators preserve entailment. The premise of #rule-name[au-intro] says precisely that $R$ is a post-fixed point of the resulting operator, so coinduction gives the conclusion. Unfolding the greatest fixed point gives both directions of #rule-name[au-open]. #qed

Only the abort branch promises to return the atomic update. A successful commit delivers the continuation, which in general gives us no way to recover the update for another attempt. The entire construction takes place in the lattice of assertions and makes no reference to execution.

== Logically atomic triples and client proofs <triples>

The client can choose many different ways of recording a successful increment. For example, one client may want a fact about the number returned while another wants to update a ghost record of the calling thread's contribution. The implementation can accommodate both by quantifying over the final postcondition.

#formal(<fig-triples>)[Logically atomic triples. The one-mask form follows Iris @linear[§3.2]. The two-mask form states the judgment used in Noel.][
  *Iris*
  $ atomic(arrow(x). med alpha,e,v. med beta,msk) eqdef
  forall Phi. med au(arrow(x). med alpha,v. med beta,Phi(v),top without msk) wand wp e post(Phi) $
  *Noel*
  $ &atomic(x. med alpha(x),e,y. med beta(x,y) med bar.v med ret thin r(x,y),msk,inner: msf) \
    &quad "iff" quad forall Q. med au(x. med alpha(x),y. med beta(x,y),Q(r(x,y)),msk,f: msf)
       tack.r wp_msk e post(Q) $
]

A logically atomic triple places the program between two pairs of angle brackets. In the Iris form at the top of @fig-triples, $msk$ is reserved for the implementation, so the client's update can use the complement. Its inner mask is $emptyset$, and the program runs at $top$. The Iris library also supports a separate return expression and private postconditions @iawp.

Noel states the triple as a judgment in the metalogic. The program starts at the outer mask $msk$, and the client supplies an atomic update with inner mask $msf$. The logical output $y$ may carry more information than the result $r(x,y)$ returned by the program. For example, a set operation could expose the new set to the proof while returning just a Boolean.

To use the triple, a client fixes $Q$ and chooses a resource $R$ that it can recover on every abort. It then proves the premise of #rule-name[au-intro] for one opening, with $Phi(x,y)=Q(r(x,y))$. Coinduction takes care of all subsequent openings. The choice of $R$ depends on how the client owns the abstract state.

#prop[Direct ownership][
  Suppose the Noel triple in @fig-triples holds and $msf subset.eq msk$. If $beta(x,y) tack.r Q(r(x,y))$ for every $y$ at a fixed $x$, then $alpha(x) tack.r wp_msk e post(Q)$.
]
#proof With direct ownership we can take $R=alpha(x)$. Reserving the difference between the masks as in @invariants lets us offer $alpha(x)$ and retain the means to restore $msk$. On abort we get back exactly $R$. On commit the premise converts the returned resource into the desired postcondition. #qed

A client sharing the state through an invariant will generally have some private resources as well. Suppose each worker has a ghost ticket that it exchanges for evidence of a successful increment. Storing the ticket in the shared invariant would give the other threads access to it. Merely asking for the evidence in the postcondition would leave us without the ticket to pay for it. We can instead keep the ticket in a private assertion $C$ throughout the failed attempts.

#prop[Shared ownership][
  Suppose the Noel triple in @fig-triples holds. Let $I eqdef exists z. med alpha(h(z)) sep B(z)$ and $msf=rest$, with $ns^arrow.t subset.eq msk$. If for all $z,y$ we have
  $ beta(h(z),y) sep B(z) sep C tack.r fupd(msf) (I sep Q(r(h(z),y))), $
  then $inv(I,ns) sep C tack.r wp_msk e post(Q)$.
]
#proof Take $R=inv(I,ns) sep C$. On opening the invariant with witness $z$, offer $alpha(h(z))$ and retain $B(z)$, the closing wand and $C$. An abort lets us reconstruct $I$ with the same witness, close the invariant and return $C$ untouched. On commit the premise supplies $I$, possibly with a new witness, together with the postcondition. Closing restores the outer mask in either case. #qed

Allocating the invariant requires a representation of $I$, as in @storage. The rule puts neither the private resource $C$ nor the postcondition $Q$ in the invariant table. We need no formula for either, and the introduction rule places no representability requirement on $R$.

== Verifying a compare-and-swap loop <cas-loop>

We can now return to the implementation. The increment is an instance of a loop that reads a cell, computes a replacement and tries to install it with a compare-and-swap. In @fig-cas the instruction $CAS$ returns the value it saw, whether or not it performed a write. The recursive call uses the same address and operation as the original call.

#program(<fig-cas>, ```text
modify(a, op) =
    old := load(a)
    (new, result) := op(old)
    seen := CAS(a, old, new)
    if seen = old then return result else modify(a, op)
```, [A read, a local computation and a conditional write.])

Let $enc(x)$ encode the abstract state $x$ as a value in memory. Suppose the pure function $op$ computes a replacement value and a result according to
$ op(enc(x)) = (enc(next(x)), out(x)) $
for every $x$. The program has access only to the encoding. In particular, we make no assumption that $enc$ is injective.

#theorem[One abstract transition][
  Suppose the call in @fig-cas steps to the indicated body and $op$ satisfies the equation above. Then the loop satisfies the following triple, with the singleton output binder omitted.
  $ atomic(x. med a mapsto enc(x),modify(a,op),a mapsto enc(next(x)) med bar.v med ret thin out(x),msk,inner: msf). $
]
#proof Fix $Q$ and write $U$ for the client's atomic update with continuation $Q(out(x))$. We apply the recursive rule of @groups with precondition $U$ and postcondition $Q$. The physical step from the call to the body justifies the use of that rule. It remains to check the body under the proposed contract.

*The read.* Opening $U$ around the load gives us $a mapsto enc(x_0)$ for some $x_0$. The load leaves the cell unchanged, so we can abort the opening and recover $U$. We keep the sampled value $o=enc(x_0)$ in a local variable. We have given up ownership of the cell and can no longer assume it still contains $o$.

*The comparison.* A fresh opening of $U$ around $CAS$ gives us $a mapsto enc(x)$ for some current state $x$. If $enc(x) != o$, the comparison leaves the cell unchanged. Aborting returns the very assertion $U$ that we need to apply the pending specification to the recursive call.

If $enc(x)=o$, the instruction writes the first projection of $op(o)$. By the equation at $x$, this is $enc(next(x))$, so we can commit with the new cell and obtain $Q(out(x))$. The same equation identifies the second projection of $op(o)$ with $out(x)$, justifying the return. #qed

Even if the cell has changed and changed back since the load, the proof goes through. The equation at the time of the successful comparison determines both the write and the return value. We never have to infer $x=x_0$.

The failed comparison brings the two coinductive arguments together. Coinduction on the atomic update explains how the implementation gets $U$ back. Coinduction on program execution explains why it may use $U$ to call itself. Both the load and the comparison have total specifications, yet the loop has only a partial one. A competing thread could win every race.

== Safety guarantees for a counter and a stack <clients>

In the counter client two threads each increment a fresh counter once. Each has a private fragment for its own entry in a ghost map. At commit it changes its contribution from zero to one. On abort it must recover the unspent fragment so that it can still account for a later success. The main thread returns either $1$ or $2$, since it can complete its increment before or after the other thread and does not wait for it to finish.

In the stack client one thread pushes a value while another pops from the same initially empty stack. The abstract state is a list. The invariant can quantify over a length $n$ and take $h(n)$ in the shared ownership rule to be the list of $n$ copies of the pushed value. The pop returns either the empty result or a singleton containing that value.

These guarantees depend on what the program stores and what the client observes. The stack compares an entire immutable list as a single value, so its proof leaves pointer reuse and safe reclamation open. The two client theorems establish safety and constrain the results of the main thread. Linearizability in the sense of Herlihy and Wing @lin relates whole histories to legal sequential histories respecting real-time order. Deriving such a relation would require a further argument.
