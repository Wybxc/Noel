#import "layout.typ": *
#import "symbols.typ": *

= A contract for a shared job <tour>
#let run = instr("tryRun")

== Transferring ownership through a shared slot <slot>

A producer stores a closure $f$ in a cell at address $a$ and gives two workers the pair $(a,f)$. Each runs the procedure in @fig-slot with its own argument $x$. The distinguished value $unit$ marks an empty slot, so we require $f != unit$.

#program(<fig-slot>, ```text
tryRun(a, f, x) =
    seen := CAS(a, f, unit)
    if seen = f then
        y := seen(x)
        return [y]
    else return unit
```, [Claiming a job from the shared slot.])

The compare-and-swap returns the old contents of $a$. If it finds $f$, it also replaces $f$ with $unit$, and the worker calls the closure it has just removed. Wrapping the result $y$ in a singleton $[y]$ distinguishes a successful call returning $unit$ from a failed attempt to claim the job.

Suppose that calling $f$ requires $P=d mapsto v$, full ownership of a private cell at $d$ with contents $v$. To transfer this permission the producer establishes the invariant
$ I eqdef (a mapsto f sep P) or a mapsto unit. $
The occupied branch owns both cells. The empty branch owns only the slot.

Consider the instant just after the comparison, while the worker still has access to the invariant body. If the slot was occupied, the write has changed $a mapsto f$ to $a mapsto unit$ and left $P$ untouched. If the slot was empty, the worker has just read $unit$. In either case it can restore $I$ using the empty branch.
$ a mapsto unit sep P tack.r I sep P, quad quad a mapsto unit tack.r I sep emp. $
By changing branches the winning worker retains $P$ for the call. The other worker acquires no private cell and returns immediately. In particular, the invariant is already closed when control passes to user code.

*The scope of an opening.* Both workers may hold the handle $inv(I,ns)$ for an invariant in namespace $ns$. Allowing both to use $I$ at will would give them simultaneous full ownership of $a$. Instead, the logic permits a thread to open the invariant for a single atomic instruction, subject to an obligation to restore it. A *mask* $msk$ records which invariant names are available. During the opening we remove all names in the namespace, leaving $msf=rest$. For $ns^arrow.t subset.eq msk$ the access rule is
$ inv(I,ns) tack.r fupd(msk,msf) (I sep (I wand fupd(msf,msk) emp)). $

The outer update changes the mask and gives the worker $I$ together with a closing wand. The wand accepts *either* branch of $I$ and restores $msk$. Between these updates the comparison satisfies the following Hoare triples, with $r$ bound to the value returned by the instruction.
$ &triple(a mapsto f sep P,CAS(a,f,unit),r. med pure(r=f) sep a mapsto unit sep P,msf) \
  &triple(a mapsto unit,CAS(a,f,unit),r. med pure(r=unit) sep a mapsto unit,msf) $
In each postcondition we can use the empty branch to apply the closing wand, just as in the informal argument. This reasoning relies on the comparison taking a single physical step. The callback could run for arbitrarily many steps, so the same argument would fail if we kept the invariant open across the call.

== Specifying an unknown callback <callback>

The worker knows which closure to call, even when it knows nothing about the representation of the closure's private state. This is the familiar problem of specifying code reached indirectly through data, studied for embedded code pointers in XCAP @xcap. A producer can supply the following contract for any precondition $P$ and any family of result assertions $Phi$.
$ always forall x. med triple(P, f(x), y. med Phi(x,y) sep P). $

Although the box $always$ makes the contract reusable, each invocation still requires a proof of $P$. To see where that proof enters, write $wp e post(Phi)$ for the assertion that justifies running $e$ safely and obtaining $Phi(v)$ if it returns $v$. We omit the mask when all names are available. In Noel the unboxed triple abbreviates $P wand wp e post(Phi)$. Specializing the boxed contract and applying the wand yields
$ (always forall z. med triple(P,f(z),y. med Phi(z,y) sep P)) sep P
   tack.r wp f(x) post(y. med Phi(x,y) sep P). $
Both workers can use the same rule. Only the winner has its input, and the winner recovers that input on return because the postcondition explicitly includes $P$. The triple in Iris @iris[Fig. 14] incorporates the box in its definition. Writing it explicitly lets us distinguish sharing a contract from transferring ownership of its precondition.

== Naming hidden preconditions <naming>

To hide the private cell from the worker we can existentially quantify over the assertion transferred by the slot. If we also hide the precondition in the callback contract, the two existential quantifiers may have different witnesses. On success the worker obtains some $Q$, whereas the contract requires some $P$. Even for the same closure, a specification that requires an entire data structure may coexist with one that requires just a single cell.

The producer therefore chooses a fresh ghost name $gamma$ for the assertion. We call #box[$gamma saved P$] a *receipt* for $P$. The receipt is a saved proposition, with the double arrow and persistent ownership of Iris 2.0 @iris2[§4.3]. Related constructions in iCAP use fractions to track sharing @saved. The producer can put one copy in the slot and supply another with the contract. Bringing the copies together yields *agreement*.
$ (gamma saved P) sep (gamma saved Q) tack.r pure(P=Q). $
This is an equality of assertions. A receipt alone gives no proof of the assertion it names. For example, we can name $fls$, so a rule extracting the named assertion would entail a contradiction.

#formal(<fig-worker>)[The worker's specification. The slot $a$, the closure $f$ and the receipt name $gamma$ are fixed.][
  *Shared state and callback*
  $ shared eqdef pure(f != unit) sep exists P. med inv((a mapsto f sep (gamma saved P) sep P) or a mapsto unit,ns) $
  $ offer(Phi) eqdef &exists P. med always (gamma saved P) sep \
      &always forall x. med triple(P,f(x),y. med Phi(x,y) sep P) $
  *The two possible results*
  $ outcome(Phi,x,r) eqdef &pure(r = unit) or \
    &(exists y. med pure(r=[y]) sep Phi(x,y) sep (exists Q. med (gamma saved Q) sep Q)) $
  *Worker rule*
  $ shared sep offer(Phi) tack.r wp run(a,f,x) post(r. med outcome(Phi,x,r)) $
]

In @fig-worker the existential in $shared$ hides the resource transferred on success, while the one in $offer(Phi)$ hides the input required by the callback. The slot stores the resource and its receipt. Since the promise about the result belongs to the offer, a producer can strengthen that promise without changing the slot.

On success the worker takes both the receipt and its associated resource, closing the invariant as before. We call the pair $exists Q. med (gamma saved Q) sep Q$ a *grant*. Unpacking the grant and the offer leaves the worker with the callback rule and
$ always (gamma saved P) sep (gamma saved Q) sep Q. $
Agreement identifies $Q$ with $P$, so the worker can call the closure. When the call returns, the worker uses the persistent receipt to package the returned $P$ into a grant again. On failure the worker returns $unit$ and owes no grant. These are the two alternatives in $outcome(Phi,x,r)$.

The proof depends only on what the comparison transfers and what agreement establishes. Consequently, a different implementation can use the same worker proof if it provides those two guarantees. The result assertion records the grant because a later client may need the resource as well as the return value.

== Two obligations behind the worker proof <questions>

The proof has so far taken the slot and the callback contract for granted. Consider what the producer must do to provide them. To install the slot, the producer must store an assertion that may itself mention other shared objects. To supply the contract for a job that calls the worker again, the producer must justify two mutually dependent specifications.

The distinction between specifying and storing an assertion matters here. A callback contract can use any semantic assertion $P$ in the assertion space $A$. To expose $P$ through an invariant, its creator needs a formula $c$ and a reusable conversion between $P$ and the denotation $den(c)$. If the creator has resources described by $H$, the condition is
$ store(P,H). $
Here $wandboth$ denotes a pair of separating implications, one in each direction. The creator also supplies the initial body. Naming $P$ so that receipts agree immediately requires more. In our construction some formula must satisfy $den(c)=P$ throughout the model. We will see why the difference matters for a callback whose contract is already available to the creator.

The second obligation would remain even if every assertion in the example had an exact representation. A receipt can establish that a worker has the right input for a call. It cannot justify assuming the call's specification. We first construct the model that makes the receipts possible, then derive the recursive proof rule that lets us verify the worker and its job together.
