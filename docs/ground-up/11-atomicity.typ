#import "layout.typ": *
#import "symbols.typ": *

= Logical atomicity of compare-and-swap loops <atomicity>
#let enc = math.upright("enc")
#let next = math.upright("next")
#let out = math.upright("out")
#let modify = instr("modify")
#let op = math.upright("op")

== Failed comparisons and retry obligations <atomic-vs-physical>

The worker of @linking returns when its comparison fails. Now consider an increment that keeps trying. Suppose a thread incrementing the counter reads $7$ and computes $8$. Before it can swap $7$ for $8$, two other threads increment the counter, raising its value to $9$. The comparison fails, leaving $9$ in memory. On its next attempt the thread reads $9$, swaps $9$ for $10$ and returns $10$.

From the client's perspective, the entire call contributes a single increment to the counter. Counting it at the first read would credit the thread with changing $7$ to $8$. Another thread made that change. Keeping the client's invariant open across the load and comparison would prevent the other threads from using it in the meantime. Although each memory instruction is physically atomic, completing the increment may require arbitrarily many such instructions.

A *logically atomic triple*, in the tradition of TaDA @tada, lets us specify the effect of a call at the one step where it commits. To justify a retry we will need two arguments. The client offers a resource $U$ that the implementation can recover after an unsuccessful attempt. We will use coinduction on an assertion to show that the offer can be renewed, and coinduction on program execution to show that the thread can safely make the next call.

== Abortable atomic updates <updates>

Consider a client that expects to establish $Q(m)$ when the increment returns $m$. The client offers the following *atomic update*.
$ U eqdef au(n. med a mapsto n, a mapsto (n+1), Q(n+1), msk, f: msf). $
Opening $U$ changes the available mask from $msk$ to $msf$ and gives the implementation $a mapsto n$ for some current value $n$. The implementation has two ways of restoring the mask. It may *abort* by returning $a mapsto n$ unchanged and recovering $U$, or it may *commit* by supplying $a mapsto (n+1)$ and obtaining $Q(n+1)$.

In the execution described above, the first load opens the update at $7$ and aborts after reading the cell. The failed comparison opens it again, this time at $9$, and also aborts. The next load opens at $9$ and restores the update once more. Only the successful comparison supplies $a mapsto 10$ and commits, establishing $Q(10)$. Between openings the witness can change. Within a single opening, however, an abort must restore the resources associated with the very same witness. Otherwise the implementation could change the counter without accounting for the change as a successful increment.

#formal(<fig-au>)[Return $alpha(x)$ to abort and recover the update, or supply $beta(x,y)$ to commit and obtain $Phi(x,y)$. Reopening may give a different witness $x'$.][
  *Atomic update and its two closing wands*
  $ &au(x. med alpha(x),y. med beta(x,y),Phi(x,y),msk,f: msf) eqdef \
    &quad nu R. med fupd(msk,msf) exists x. med alpha(x) sep \
    &quad quad ((alpha(x) wand fupd(msf,msk) R) and \
    &quad quad (forall y. med beta(x,y) wand fupd(msf,msk) Phi(x,y))) $
  *Introduction by coinduction and opening by unfolding*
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

The general definition in @fig-au allows a client to offer resources $alpha(x)$ describing an abstract input $x$, in exchange for resources $beta(x,y)$ describing the effect of the operation and its logical output $y$. The continuation $Phi(x,y)$ determines what the implementation receives in return on commit. The input $x$ remains in scope to the right of the bar, allowing the postcondition and continuation to relate the outcome to the state at which the operation commits. In the increment example, the type of $y$ is a singleton, so we omit its binder. We adopt the angle-bracket notation of Iris @linear[§3.2], displaying both masks of the accessor @ia.

Both Iris @ia and Noel define the atomic update as a greatest fixed point in the lattice of assertions. The recursive occurrence lies in the result of the abort wand. To establish an atomic update, the client therefore needs an assertion that supplies the required opening and can be recovered after any abort. Coinduction extends this guarantee to arbitrarily many openings.

The abort and commit wands are combined using additive conjunction $and$, so both alternatives work with the same resources. Combining them with separating conjunction would allow the implementation to set the abort wand aside while using the commit wand. The additive conjunction gives the implementation a choice, with a guarantee of recovery only on abort. There is no general uniqueness theorem here. A particular closing wand might be persistent, or the commit continuation might supply the update again.

#lemma[Introducing and opening an atomic update][
  The rules #rule-name[au-intro] and #rule-name[au-open] in @fig-au hold for all masks and assertions $alpha(x)$, $beta(x,y)$ and $Phi(x,y)$.
]
#proof
The abort wand is monotone in its consequent, and all the enclosing operations preserve entailment. Hence the defining operator is monotone, and the premise of #rule-name[au-intro] states precisely that $R$ is a post-fixed point. The conclusion follows by coinduction. Unfolding the greatest fixed point gives both directions of #rule-name[au-open].
#qed

We can therefore recover $U$ on abort without a physical step. It remains to justify the program that will use it.

== Logically atomic triples and client reasoning <triples>

Different clients of the increment may seek different guarantees from its successful transition. One may want only a fact about the returned number, while another may use the transition to record its contribution to the counter in ghost state. By quantifying over the final postcondition, we can give the implementation one specification that accommodates both clients.

#formal(<fig-triples>)[Logically atomic triples. Iris @linear[§3.2] uses masks $top without msk$ and $emptyset$ for the update. In Noel, $y$ is the logical output and $r(x,y)$ is the return value.][
  *Iris* (an assertion with a separating implication)
  $ atomic(arrow(x). med alpha,e,v. med beta,msk) eqdef
  forall Phi. med au(arrow(x). med alpha,v. med beta,Phi(v),top without msk) wand wp e post(Phi) $
  *Noel* (a family of entailments indexed by the postcondition $Q$)
  $ &atomic(x. med alpha(x),e,y. med beta(x,y) med bar.v med ret thin r(x,y),msk,inner: msf) \
    &quad "iff" quad forall Q. med au(x. med alpha(x),y. med beta(x,y),Q(r(x,y)),msk,f: msf)
       tack.r wp_msk e post(Q) $
]

The two pairs of angle brackets in @fig-triples delimit the abstract precondition and postcondition. In the one-mask presentation of Iris, the implementation reserves $msk$ for its own use. The client's atomic update uses the complement of this mask with inner mask $emptyset$, while the program itself runs at $top$. The Iris library also allows a separate return expression and private postconditions @iawp.

The judgment used in Noel makes both masks explicit. The program runs at the outer mask $msk$, and the client's update moves from $msk$ to $msf$ and back. We also distinguish the logical output $y$ from the actual return value $r(x,y)$. An operation on a set, for instance, can expose the updated set to the proof while returning only a Boolean to the program.

There is a difference in where we can use these specifications. The Iris triple is an assertion built with a wand. In Noel the atomic *update* is an assertion, but the atomic *triple* is a family of entailments quantified over $Q$ in the metalogic. To place the triple itself under a box, in an invariant, or inside a procedure contract we would need to internalize it.

For a client applying the Noel triple, it suffices to provide an atomic update for the desired postcondition $Q$. The client chooses an assertion $R$ that supplies the resources for one opening and can be restored on abort. By #rule-name[au-intro], establishing this single obligation with $Phi(x,y)=Q(r(x,y))$ suffices to justify subsequent openings. A client that already owns the abstract precondition can meet this obligation directly.

#prop[Direct ownership][
  Suppose the Noel triple in @fig-triples holds and $msf subset.eq msk$. If $beta(x,y) tack.r Q(r(x,y))$ for every $y$ at a fixed $x$, then $alpha(x) tack.r wp_msk e post(Q)$.
]
#proof
Take $R = alpha(x)$. Reserving the permissions in the difference between the masks as in @invariants allows us to offer $alpha(x)$ while retaining the resources needed to restore $msk$. On abort we recover $R$ unchanged. On commit, the premise establishes the desired postcondition from the returned resources. #rule-name[au-intro] gives the required atomic update, to which we apply the triple.
#qed

When ownership is shared, the client may need additional private resources that are available only to the particular thread performing the operation. For the counter, a thread might hold a ticket that it will exchange on commit for evidence of its contribution. Keeping the ticket in a separate assertion $C$ allows the thread to retain it across every unsuccessful attempt. The following rule separates the part of the invariant body offered to the implementation from a remainder $B(z)$ that the client keeps in order to restore the invariant.

#prop[Shared ownership][
  Suppose the Noel triple in @fig-triples holds. Let $I eqdef exists z. med alpha(h(z)) sep B(z)$ and $msf=rest$, with $ns^arrow.t subset.eq msk$. If for all $z,y$ we have
  $ beta(h(z),y) sep B(z) sep C tack.r fupd(msf) (I sep Q(r(h(z),y))), $
  then $inv(I,ns) sep C tack.r wp_msk e post(Q)$.
]
#proof
Take $R = inv(I,ns) sep C$. Opening the invariant gives a witness $z$, allowing us to offer $alpha(h(z))$ while retaining $B(z)$, the closing wand and $C$. On abort, the returned resources allow us to reestablish $I$ with the same witness $z$. We close the invariant and retain $C$ unchanged, recovering $R$.

On commit, the premise supplies $I$, possibly with a different witness, together with the required postcondition. Closing the invariant restores the outer mask. The two cases establish the premise of #rule-name[au-intro], giving the client's atomic update and hence the desired program judgment.
#qed

Allocating the invariant requires a representation of $I$ as in @storage. The client needs no formula for $C$ or $Q$, and #rule-name[au-intro] puts no such requirement on $R$. The greatest fixed point defining the update lives in the full space of semantic assertions.

== Verification of a compare-and-swap loop <cas-loop>

We now generalize the counter increment to an operation that computes a new abstract state together with a result. The loop in @fig-cas reads a cell, computes the replacement and result locally, and attempts to install the replacement through a compare-and-swap. On failure it tries again.

Let $enc(x)$ represent an abstract state $x$ as a machine value. We assume that the pure function $op$ computes a replacement value and a return value satisfying
$ op(enc(x)) = (enc(next(x)), out(x)) $
for every $x$. The comparison operates on the machine representation alone, and we make no assumption that $enc$ is injective.

#program(<fig-cas>, ```text
modify(a, op) =
    old := load(a)
    (new, result) := op(old)
    seen := CAS(a, old, new)
    if seen = old then return result else modify(a, op)
```, [On a failed comparison, the loop discards both outputs of `op` and retries.])

#theorem[One abstract transition][
  Suppose the call in @fig-cas takes a unique state-preserving step to the indicated body without spawning children and $op$ satisfies the equation above. Then the loop satisfies the following triple, with the singleton output binder omitted.
  $ atomic(x. med a mapsto enc(x),modify(a,op),a mapsto enc(next(x)) med bar.v med ret thin out(x),msk,inner: msf). $
]
#proof
Fix $Q$ and write $U$ for the client's atomic update with continuation $Q(out(x))$. We propose a recursive specification with precondition $U$ and postcondition $Q$. The assumed call transition supplies the physical step into the body required by @groups, so we must verify the body under this proposed contract.

*The load.* Opening $U$ around the load yields $a mapsto enc(x_0)$ for some abstract state $x_0$. After reading the encoded value, we return the cell unchanged and abort, recovering $U$. The program retains the sampled machine value $o$ and uses it to compute both the replacement and its result. The proof need not retain the witness $x_0$. In fact, the Lean specification used for the load promises only to return $U$.

*The compare-and-swap.* Opening $U$ afresh around the $CAS$ yields $a mapsto enc(x)$ for the state at the time of the comparison. If $enc(x) != o$, the comparison leaves the cell unchanged. We abort and recover $U$, which is precisely the precondition required by the recursive specification available in the open proof.

If $enc(x) = o$, the instruction writes the first projection of $op(o)$. By the assumed equation at the current witness $x$, this value is $enc(next(x))$. We can therefore commit the atomic update with the modified cell and obtain $Q(out(x))$. The same equation identifies the second projection of $op(o)$ with $out(x)$, establishing the required postcondition for the return.

Both cases establish the open judgment for the body. Discharging the proposed specification by @groups yields the closed judgment with precondition $U$ and postcondition $Q$. Since $Q$ was arbitrary, this proves the logically atomic triple.
#qed

The proof never infers $x=x_0$. Other threads may have changed the cell and restored its old value. Even without interference, distinct abstract states could have the same encoding. On success, $enc(x)=o$ lets us apply the equation for $op$ at the *current* witness.

At the failed comparison we used both coinduction arguments. The abort wand gave us $U$ back. The recursive hypothesis let us spend $U$ on another call, and the call step allowed us to discharge the hypothesis. Even though the load and the comparison have total specifications, the loop has a partial one. Other threads could win every comparison.

== Client guarantees for a counter and a single-cell stack <clients>

The next two clients start from arbitrary finite heaps. In each, the parent runs concurrently with a child and never joins it. What matters to the parent's result is the order in which their operations commit.

*The counter.* Two threads increment a fresh counter initially set to $0$. The invariant relates the physical count $n$ to entries $x$ and $y$ in a ghost map, one for each thread. Each entry is $0$ or $1$, and the invariant requires $n=x+y$.

Each thread holds a private ticket for its own entry, initially $0$. The ticket serves as $C$ in the shared ownership proposition. If the operation aborts, the ticket is retained and the ghost map is unchanged. On commit, the ticket establishes that the entry for the committing thread is still $0$, while the invariant ensures that the entry of the other thread is at most $1$. Updating the former to $1$ makes the new count $n+1$ either $1$ or $2$. If the main thread returns, its result is the value of the counter immediately after its own commit. The other thread may have incremented the counter again before that result is returned.

*The stack.* A child pushes $v$ onto an initially empty stack, while the parent attempts to pop an element. This example needs only the heap bank and takes $C=emp$. The invariant quantifies over a length $n$, with $h(n)$ in the shared ownership proposition denoting the list of $n$ copies of $v$ and with $B(n)=emp$. The parent, if it returns, gets $unit$ for an empty list and $[v]$ otherwise.

The stack representation compares an entire immutable list as a single machine value. Pointer reuse and safe reclamation in a pointer-based implementation remain open. The two client theorems establish safety of the threads and constrain the main thread's return value. Linearizability in the sense of Herlihy and Wing @lin is a property of concurrent histories, relating invocations and responses, including pending calls, to legal sequential histories respecting real-time order. Establishing that relation from our logically atomic specifications would require an additional argument.
