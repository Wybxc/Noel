#import "layout.typ": *
#import "symbols.typ": *

= A contract for a shared job <tour>
#let run = instr("tryRun")

== Claiming ownership from a shared slot <slot>

Picture a producer that stores a closure $f$ in a memory cell at address $a$ and hands two workers the pair $(a,f)$. Each worker runs the procedure in @fig-slot with its own argument $x$. Because the distinguished value $unit$ marks an empty slot, we require $f != unit$.

#program(<fig-slot>, ```text
tryRun(a, f, x) =
    seen := CAS(a, f, unit)
    if seen = f then
        y := seen(x)
        return [y]
    else return unit
```, [Claiming and running a job from the shared slot.])

The compare-and-swap returns the old contents of $a$. If it finds $f$, it overwrites the cell with $unit$, and the winning worker calls the closure it has just removed. Wrapping the return value $y$ in a singleton $[y]$ distinguishes a successful call that happens to return $unit$ from a failed attempt to claim the job.

Suppose for now that calling $f$ requires $P=d mapsto v$, full ownership of a private cell at $d$ holding $v$. Giving the cell to either worker in advance would leave the other unable to make the call if it won. The producer can defer the choice by placing both the slot and the private cell in an invariant
$ I eqdef (a mapsto f sep P) or a mapsto unit. $
The occupied branch owns both cells, while the empty branch owns only the slot.

Suppose the worker can borrow the invariant body for the duration of the compare-and-swap. Look at what it holds immediately after the instruction. If the slot was occupied, the write replaced $a mapsto f$ with $a mapsto unit$ and left $P$ untouched. If the slot was empty, the worker merely read $unit$. Either way, the worker can restore $I$ through the empty branch.
$ a mapsto unit sep P tack.r I sep P, quad quad a mapsto unit tack.r I sep emp. $
By switching branches, the winning worker keeps $P$ for the call. The other worker acquires no private cell and returns right away. By the time control passes to user code, the invariant is already closed.

There is a catch. Both workers hold the invariant handle $inv(I,ns)$ in namespace $ns$. If each could extract $I$ at will, both could claim full ownership of $a$. The rule we use allows a worker to open the invariant around a single atomic instruction, provided it restores the invariant before taking another step. A *mask* $msk$ records which invariant names remain available. Write $ns^arrow.t$ for the set of names in $ns$. Opening the invariant removes these names from the mask, leaving $msf=rest$. Whenever $ns^arrow.t subset.eq msk$, the access rule is
$ inv(I,ns) tack.r fupd(msk,msf) (I sep (I wand fupd(msf,msk) emp)). $

The outer update shrinks the mask and gives the worker $I$ paired with a closing wand. That wand accepts *either* branch of $I$ and restores $msk$. Between those updates, the compare-and-swap satisfies two Hoare triples, with $r$ bound to the value returned by the instruction.
$ &triple(a mapsto f sep P,CAS(a,f,unit),r. med pure(r=f) sep a mapsto unit sep P,msf) \
  &triple(a mapsto unit,CAS(a,f,unit),r. med pure(r=unit) sep a mapsto unit,msf) $
Each postcondition supplies the empty branch, which discharges the closing wand exactly as in our informal trace. The two updates surround a single physical step. Since the callback may run for arbitrarily many steps, this argument would fail if we tried to keep the invariant open across the call.

== Specifying an unknown callback <callback>

At the call $f(x)$, the worker knows which closure to invoke and may know very little about its private state. Specifying code reached indirectly through data is a familiar problem, studied for embedded code pointers in XCAP @xcap. Here the producer can supply a contract for an arbitrary precondition $P$ and family of result assertions $Phi$.
$ always forall x. med triple(P, f(x), y. med Phi(x,y) sep P). $

The box $always$ makes the contract reusable across threads, yet each invocation still requires a proof of $P$. To see where that proof enters, write $wp e post(Phi)$ for the assertion justifying that $e$ runs safely and yields $Phi(v)$ if it returns $v$, omitting the mask when all names are available. In Noel, the unboxed triple abbreviates $P wand wp e post(Phi)$. Specializing the boxed contract and applying the wand yields
$ (always forall z. med triple(P,f(z),y. med Phi(z,y) sep P)) sep P
   tack.r wp f(x) post(y. med Phi(x,y) sep P). $
Both workers can hold the same rule, but only the winner receives $P$ from the slot. For our private cell this rules out a second full owner. In general $P$ might itself be duplicable. In either case the winner recovers $P$ on return because the postcondition explicitly includes it. The triple in Iris @iris[Fig. 14] folds the box into its definition. Writing the box explicitly in Noel separates sharing a contract from transferring ownership of its precondition.

== Receipts, grants, and hidden preconditions <naming>

We can now hide the private cell by existentially quantifying over the assertion transferred by the slot. If we also hide the precondition in the callback contract, however, the two existential quantifiers may have different witnesses. On a winning compare-and-swap the worker obtains some $Q$, whereas the callback contract demands some $P$. Even for the same closure, a specification requiring an entire data structure can coexist with one requiring a single cell.

To tie the two witnesses together without exposing what $P$ is, the producer picks a fresh ghost name $gamma$ for the assertion. We call #box[$gamma saved P$] a *receipt* for $P$. This is a saved proposition. We follow Iris 2.0 @iris2[§4.3] in the double-arrow notation and in making receipts persistent. Related constructions in iCAP use fractions to track sharing @saved. The producer places one copy in the slot and supplies another alongside the callback contract. In Iris 2.0, bringing the copies together gives an equivalence under the later modality. Here we obtain *agreement* immediately.
$ (gamma saved P) sep (gamma saved Q) tack.r pure(P=Q). $
This is an equality of assertions. A receipt alone gives no proof of the assertion it names. Nothing stops a producer from naming $fls$, so any rule that extracted the named assertion from a receipt alone would entail a contradiction.

#formal(<fig-worker>)[The worker's specification, with slot $a$, closure $f$, and receipt name $gamma$ fixed.][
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

In @fig-worker, the existential in $shared$ hides the resource transferred on success, while the existential in $offer(Phi)$ hides the input required by the callback. The contract lives in the offer, separate from the invariant. To strengthen the promise $Phi$ about the return value, the producer need only prove a stronger offer. The slot can stay as it is.

On a successful compare-and-swap, the winning worker takes both the receipt and its associated resource, closing the invariant as before. We call the pair $exists Q. med (gamma saved Q) sep Q$ a *grant*. Unpacking the grant and the offer leaves the worker with the callback rule and
$ always (gamma saved P) sep (gamma saved Q) sep Q. $
Agreement identifies $Q$ with $P$, so the worker holds the exact precondition the closure needs. When the call returns, the worker uses the persistent receipt to package the returned $P$ back into a grant. On failure, the worker returns $unit$ and owes no grant. Those two cases are the alternatives in $outcome(Phi,x,r)$.

The worker proof uses just the guarantee about what the comparison transfers and the agreement rule for receipts. In @mechanization we will see how this lets the same proof work for any slot implementation with that interface.

== Two obligations for the producer <questions>

So far the worker has taken both the shared slot and the callback contract for granted. Turn now to the producer that must supply them. Two obligations surface right away. To install the slot, the producer must store an assertion that may itself mention other shared objects. To supply the contract for a job that calls the worker again, the producer must justify two mutually dependent specifications.

The first obligation turns on the gap between specifying an assertion and storing it. A callback contract may use any semantic assertion $P$ in the assertion space $A$. Exposing $P$ through an invariant requires more. Its creator needs a formula $c$ and a reusable conversion between $P$ and the denotation $den(c)$. When the creator holds resources described by $H$, that supported representation condition is
$ store(P,H). $
Here $wandboth$ denotes a pair of separating implications, one in each direction. To allocate the invariant, the creator must also establish $H tack.r P$ for its initial body. Both entailments start from the same $H$. We will see how to use them without duplicating the resources. Naming $P$ so that receipts agree immediately is stricter still. In our construction, some formula must satisfy $den(c)=P$ throughout the model. We will see why this difference matters for a callback whose contract is already available to the creator.

Even if every assertion in our example had an exact representation, the second obligation would remain. Combining the grant's receipt and resource with the matching receipt in the offer discharges the callback's premise, yet none of that justifies assuming the callback's specification in the first place. We first construct the model that makes receipts possible, then derive the recursive proof rule that lets us verify the worker and its job together.
