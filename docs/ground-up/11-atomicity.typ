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

#formal(<fig-au>)[Atomic updates. After an abort, reopening the update may yield a different witness $x'$.][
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

#formal(<fig-triples>)[Logically atomic triples. The logical result $y$ may differ from the return value $r(x,y)$. In the last rule $T$ stands for the same operation, assertions and return expression on both sides.][
  *Permissions* $D$ *reserved for the implementation*
  $ &atomic(x. med alpha(x),e,y. med beta(x,y) med bar.v med ret thin r(x,y),D) eqdef \
    &quad forall Q. med au(x. med alpha(x),y. med beta(x,y),Q(r(x,y)),top without D,f: emptyset)
       wand wp_top e post(Q) $
  *Explicit opening from* $msk$ *to* $msf$
  $ &atomic(x. med alpha(x),e,y. med beta(x,y) med bar.v med ret thin r(x,y),msk,inner: msf) eqdef \
    &quad forall Q. med au(x. med alpha(x),y. med beta(x,y),Q(r(x,y)),msk,f: msf)
       wand wp_msk e post(Q) $
  #named-rules(
    ("atomic-reserve", $T_(top,D) tack.r T_D$),
  )
]

The increment offers a useful way to read the first definition. The client chooses $Q$. At the successful comparison, the implementation receives ownership of the current counter value $n$, returns ownership of $n+1$ and obtains $Q(n+1)$. In the general case the logical output $y$ can reveal more than the program returns. A set operation might expose the new set to the proof while returning just a Boolean to the program.

*Which permissions are available.* The single mask $D$ follows the convention of Iris @linear[§3.2] @iawp. The operation runs at $top$ and reserves $D$ for its own use. The client can therefore open invariants in $top without D$ and must restore these permissions on either exit. The second definition lets us specify the opening directly. The operation runs at $msk$ and receives an update from $msk$ to $msf$ and back.

Rule #rule-name[atomic-reserve] converts one kind of proof into the other. Suppose we have proved a triple with opening $top$ to $D$. A client of the single-mask triple provides an update from $top without D$ to $emptyset$. Frame $D$ around this opening and around each closing wand. The opening now goes from $top$ to $D$ and both exits return to $top$. On abort we recover the original update, so #rule-name[au-intro] justifies the construction for every retry. This explains why the implication holds even though the two protocols have different masks.

*Using a contract as a resource.* The quantifier and wand in @fig-triples belong to the assertion logic. A client holding the triple $T$ can specialize it to $Q$ and supply the corresponding update by #rule-name[wand-elim]. This is #rule-name[atomic-elim] in @fig-atomic-clients. It spends the spatial contract. A library generally proves $tack.r T$, which lets any client obtain it again. Universal introduction and the wand adjunction identify this validity judgment with the familiar proof obligation for every client postcondition, as stated in #rule-name[atomic-valid].

#formal(<fig-atomic-clients>)[Client rules for either triple $T$ in @fig-triples. Write $cal(M)$ for its execution mask, $msk,msf$ for the masks of its update $U_Q$, and $I$ for the invariant body.][
  $ U_Q &eqdef au(x. med alpha(x),y. med beta(x,y),Q(r(x,y)),msk,f: msf) \
    I &eqdef exists z. med alpha(h(z)) sep B(z) $
  #named-rules(
    ("atomic-valid", $(tack.r T) quad "iff" quad forall Q. med (U_Q tack.r wp_(cal(M)) e post(Q))$),
    ("atomic-elim", $T sep U_Q tack.r wp_(cal(M)) e post(Q)$),
    [*Direct ownership*],
    ("atomic-seq", $tack.r T quad msf subset.eq msk quad forall y. med beta(x,y) tack.r Q(r(x,y))$,
      $alpha(x) tack.r wp_(cal(M)) e post(Q)$),
    [*Shared ownership*],
    ("atomic-inv", $tack.r T quad ns^arrow.t subset.eq msk quad msf subset.eq rest \
      forall z,y. med beta(h(z),y) sep B(z) sep C tack.r fupd(rest) (I sep Q(r(h(z),y)))$,
      $inv(I,ns) sep C tack.r wp_(cal(M)) e post(Q)$),
  )
]

To supply the update, a client chooses a resource $R$ that suffices for one opening and is returned on abort. The rule #rule-name[au-intro] takes care of repeated openings. We show two common choices for $R$.

*Direct ownership.* For #rule-name[atomic-seq], take $R=alpha(x)$. Reserve the difference between the masks as in @masks and offer $alpha(x)$ to the implementation. On abort it returns $R$ unchanged. On commit the premise establishes the desired postcondition from $beta(x,y)$. In either case the reserved permissions restore the outer mask.

*Shared ownership.* For #rule-name[atomic-inv], take $R=inv(I,ns) sep C$. Here $C$ is a private resource such as a ticket that a thread will spend only on commit. By #rule-name[inv-access] we obtain a witness $z$ and offer $alpha(h(z))$, retaining $B(z)$, the closing wand and $C$. The opening reaches $rest$. If the update requires a smaller inner mask $msf$, we set aside the difference and restore it before using either closing wand.

On abort we receive $alpha(h(z))$ back. Together with $B(z)$ this restores the same witness of $I$. We close the invariant and retain $C$, recovering $R$. On commit the premise uses $beta(h(z),y)$, $B(z)$ and $C$ to give back $I$, possibly with a new witness, together with the postcondition for $r(h(z),y)$. Closing the invariant restores the outer mask. These are exactly the two branches of #rule-name[au-intro].

A client may place $T$ in a larger assertion, for example as a precondition of another operation. Installing an invariant still requires a representation of its body as in @storage. Neither #rule-name[atomic-seq] nor #rule-name[atomic-inv] imposes a representation requirement on $Q$, and the latter allows arbitrary private resources $C$.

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
  $ tack.r atomic(x. med a mapsto enc(x),modify(a,op),a mapsto enc(next(x)) med bar.v med ret thin out(x),msk,inner: msf). $
]
#proof
By #rule-name[atomic-valid], fix $Q$ and write $U$ for the client's update with continuation $Q(out(x))$. We propose a recursive specification with precondition $U$ and postcondition $Q$. The assumed call transition supplies the physical step into the body required by @groups, so we must verify the body under this proposed contract.

*The load.* First prove a closed total specification of the load. By #rule-name[wp-atomic] we can use #rule-name[au-open] around this instruction. Opening $U$ yields $a mapsto enc(x_0)$ for some abstract state $x_0$. After #rule-name[heap-load] returns the encoded value, we return the cell unchanged and abort, recovering $U$. The program retains the sampled machine value $o$ and uses it to compute both the replacement and its result. The proof need not retain the witness $x_0$. In fact, the Lean specification used for the load promises only to return $U$.

*The compare-and-swap.* Opening $U$ afresh around the $CAS$ yields $a mapsto enc(x)$ for the state at the time of the comparison. If $enc(x) != o$, #rule-name[heap-cas-fail] leaves the cell unchanged. We abort and recover $U$, which is precisely the precondition required by the recursive specification available in the open proof.

If $enc(x) = o$, #rule-name[heap-cas-suc] writes the first projection of $op(o)$. By the assumed equation at the current witness $x$, this value is $enc(next(x))$. We can therefore commit the atomic update with the modified cell and obtain $Q(out(x))$. The same equation identifies the second projection of $op(o)$ with $out(x)$, establishing the required postcondition for the return.

Both the load and the comparison now have closed total specifications. Apply #rule-name[twp-wp] and #rule-name[open-known] to bring them into the body proof, and use #rule-name[open-cut] to sequence them. On failure the proposed recursive triple accepts $U$. On success we return the computed result. Rule #rule-name[rec-group] discharges the single recursive assumption, giving the closed entailment from $U$ to $wp_msk modify(a,op) post(Q)$. Since $Q$ was arbitrary, #rule-name[atomic-valid] establishes the triple.
#qed

The proof never infers $x=x_0$. Other threads may have changed the cell and restored its old value. Even without interference, distinct abstract states could have the same encoding. On success, $enc(x)=o$ lets us apply the equation for $op$ at the *current* witness.

At the failed comparison we used both coinduction arguments. The abort wand gave us $U$ back. The recursive hypothesis let us spend $U$ on another call, and the call step allowed us to discharge the hypothesis. Even though the load and the comparison have total specifications, the loop has a partial one. Other threads could win every comparison.

== Client guarantees for a counter and a single-cell stack <clients>

The counter and stack interfaces export the single-mask contract by #rule-name[atomic-reserve]. Both clients choose $D=emptyset$. The implementation needs no private invariants, so the whole mask is available to the client at each opening.

Both programs start from arbitrary finite heaps. In each, the parent runs concurrently with a child and never joins it. What matters to the parent's result is the order in which their operations commit.

*The counter.* Two threads increment a fresh counter initially set to $0$. The invariant relates the physical count $n$ to entries $x$ and $y$ in a ghost map, one for each thread. Each entry is $0$ or $1$, and the invariant requires $n=x+y$.

Each thread holds a private ticket for its own entry, initially $0$. The ticket serves as $C$ in the premise of #rule-name[atomic-inv]. If the operation aborts, the ticket is retained and the ghost map is unchanged. On commit, the ticket establishes that the entry for the committing thread is still $0$, while the invariant ensures that the entry of the other thread is at most $1$. Updating the former to $1$ makes the new count $n+1$ either $1$ or $2$. If the main thread returns, its result is the value of the counter immediately after its own commit. The other thread may have incremented the counter again before that result is returned.

*The stack.* A child pushes $v$ onto an initially empty stack, while the parent attempts to pop an element. This example needs only the heap bank and takes $C=emp$. The invariant quantifies over a length $n$, with $h(n)$ in #rule-name[atomic-inv] denoting the list of $n$ copies of $v$ and with $B(n)=emp$. The parent, if it returns, gets $unit$ for an empty list and $[v]$ otherwise.

The stack representation compares an entire immutable list as a single machine value. Pointer reuse and safe reclamation in a pointer-based implementation remain open. The two client theorems establish safety of the threads and constrain the main thread's return value. Linearizability in the sense of Herlihy and Wing @lin is a property of concurrent histories, relating invocations and responses, including pending calls, to legal sequential histories respecting real-time order. Establishing that relation from our logically atomic specifications would require an additional argument.
