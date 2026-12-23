#import "layout.typ": *
#import "symbols.typ": *

= A contract for a shared job <tour>
#let run = instr("tryRun")

== Claiming ownership from a shared slot <slot>

A producer stores a closure $f$ at address $a$ and gives each of two workers the pair $(a,f)$. Each worker runs the procedure in @fig-slot with its own argument $x$. Because $unit$ marks an empty slot, we require $f != unit$.

The compare-and-swap returns the old contents of $a$. If it finds $f$, it clears the slot by writing $unit$. The winner then calls the closure it has just removed. Wrapping the result $y$ in a singleton $[y]$ distinguishes a successful call that happens to return $unit$ from a failed claim.

#program(<fig-slot>, ```text
tryRun(a, f, x) =
    seen := CAS(a, f, unit)
    if seen = f then
        y := seen(x)
        return [y]
    else return unit
```, [Claiming and running a job from the shared slot.])

Suppose calling $f$ requires $P=d mapsto v$, full ownership of a private cell. Giving $P$ to either worker in advance would leave the other unable to justify the call if it won. The producer defers the choice by putting both cells in one invariant.
$ I eqdef (a mapsto f sep P) or a mapsto unit. $
The occupied branch owns both cells, and the empty branch owns only the slot.

If a worker borrows $I$ for the compare-and-swap, either outcome lets it restore $I$ through the empty branch. On success, the write replaces $a mapsto f$ with $a mapsto unit$ and leaves $P$ untouched. On failure, the worker reads $unit$.
$ a mapsto unit sep P tack.r I sep P, quad quad a mapsto unit tack.r I sep emp. $
The winner keeps $P$ for the call, the loser returns right away, and the invariant is closed before user code runs.

Both workers hold a persistent handle $inv(I,ns)$ to the same invariant. Extracting $I$ freely from each copy would duplicate ownership of $a$. Instead we use a *mask* $msk$ to record which invariant names are available. The assertion $fupd(msk,msf) Q$ permits a logical change of resources that takes us from mask $msk$ to mask $msf$ and establishes $Q$. It takes no program step.

Write $ns^arrow.t$ for the set of names in the namespace $ns$. Opening the invariant requires $ns^arrow.t subset.eq msk$ and leaves $msf=rest$. With these names unavailable, even a second copy of the handle cannot open the same invariant again.
$ inv(I,ns) tack.r fupd(msk,msf) (I sep (I wand fupd(msf,msk) emp)). $
The outer update shrinks the mask and yields $I$ with a closing wand that accepts either branch of $I$ and restores $msk$. The following triples describe the compare-and-swap between these updates. The subscript gives the mask and $r$ binds the old value returned by the instruction.
$ &triple(a mapsto f sep P,CAS(a,f,unit),r. med pure(r=f) sep a mapsto unit sep P,msf) \
  &triple(a mapsto unit,CAS(a,f,unit),r. med pure(r=unit) sep a mapsto unit,msf) $
Either postcondition supplies the empty branch and lets us restore the mask. The invariant can stay open for just one physical step. The callback may take arbitrarily many.

== Specifying an unknown callback <callback>

As in XCAP's treatment of embedded code pointers @xcap, the worker can reason about an indirect call from the closure's contract. For a precondition $P$ and result family $Phi$ the producer supplies
$ always forall x. med triple(P, f(x), y. med Phi(x,y) sep P). $
The box $always$ makes the contract reusable across threads, yet each call still requires $P$. Write $wp e post(Phi)$ for the assertion that $e$ runs safely and yields $Phi(v)$ if it returns $v$, omitting the mask when all names are available. In Noel, the unboxed triple abbreviates $P wand wp e post(Phi)$. Specializing the contract and applying the wand yields
$ (always forall z. med triple(P,f(z),y. med Phi(z,y) sep P)) sep P
   tack.r wp f(x) post(y. med Phi(x,y) sep P). $
Both workers can share the contract, while only the winner gets $P$ from the slot. For a private cell that rules out a second owner, though in general $P$ may be duplicable. Either way, the postcondition returns $P$. Iris @iris[Fig. 14] folds the box into its triple. In Noel we write it explicitly.

The worker's proof may even use the contract as a hypothesis while the job calls back into the worker. Assuming the contract still leaves us to supply $P$. The hypothesis lets us reason about the call, and the invariant tells us who can make it.

== Receipts, grants, and hidden preconditions <naming>

One way to hide $P$ is to put the slot and callback contract in a single package. Writing $S(P)$ for the slot handle and $T(P,Phi)$ for the reusable contract, the producer could give each worker
$ exists P. med S(P) sep T(P,Phi). $
This works. After unpacking, the worker can even split the two parts as long as it retains their common witness. It need never learn the definition of $P$.

We want the producer to be free to distribute the slot handle before proving the callback contract. Later it might even offer different clients different guarantees $Phi$ for the same job. If each package hides its own witness, the slot yields some $Q$ and the contract requires some $P$. Knowing $f$ does not identify that witness. One contract for $f$ may require a single cell, another a whole data structure.

To link independently sealed packages without exposing $P$, the producer allocates a fresh ghost name $gamma$ for a persistent *receipt* #box[$gamma saved P$]. This is a saved proposition. We borrow the double arrow and persistence from Iris 2.0 @iris2[§4.3]. Related constructions in iCAP track sharing with fractions @saved. The producer puts one copy in the slot and another in the offer. In Iris 2.0 the copies yield a delayed equivalence. In Noel they give immediate *agreement*.
$ (gamma saved P) sep (gamma saved Q) tack.r pure(P=Q). $
We pay for this rule at allocation. The stored description must determine the assertion on every resource. The private cell meets this condition, as does the assertion $fls$. A receipt identifies its assertion and never supplies it. Extracting $fls$ from a receipt for it would immediately give a contradiction.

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

In @fig-worker the existential in $shared$ sits *outside* the invariant. The producer installs the slot for a fixed $P$, then hides it. The offer hides its witness separately. A stronger $Phi$ needs a new offer and leaves the slot alone.

The winner takes a *grant* $exists Q. med (gamma saved Q) sep Q$ and closes the invariant. The receipt identifies the assertion and $Q$ supplies the resource. Unpacking both the grant and the offer leaves the callback contract together with
$ always (gamma saved P) sep (gamma saved Q) sep Q. $
Agreement equates $Q$ with $P$, giving the closure its exact precondition. On return, the worker pairs $P$ with the receipt to rebuild a grant. On failure, it returns $unit$ and owes no grant. Those two cases form $outcome(Phi,x,r)$. Because this proof uses only the slot's transfer guarantee and receipt agreement, @mechanization reuses it for any slot implementation with that interface.

== What the producer must supply <questions>

The producer now faces two obligations. To install the slot invariant, it must supply the initial resources and ensure that every client can recover the promised assertion on opening and return it on closing. A handle may carry persistent facts supplied at installation. The two receipts must identify the same hidden assertion even when the slot and the offer arrive separately.

The second obligation arises when the job calls the worker back. A grant and a matching receipt give the worker the resources to invoke the job. They cannot tell it whether the job meets its contract. Discharging both contracts together requires checking each body under the proposed contracts and verifying that every call takes a physical step into its body.
