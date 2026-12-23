#import "layout.typ": *
#import "symbols.typ": *

= A reentrant worker in HeapLang <linking>
#let alloc = instr("alloc")
#let free = instr("free")
#let write = instr("store")
#let race = instr("race")
#let next = math.upright("next")
#let forkpost = $Phi_"f"$

The job in @fig-worker can itself be a client of the worker. There is a useful order in which to verify this program. We can check both bodies assuming an abstract slot, then supply a concrete slot whose invariant makes no mention of either body proof.

== Mutual recursion between a worker and its job <reentry>

The closures in @fig-jobs capture the same pair $[a,d]$ of addresses. The worker can reconstruct the job closure $f$ it expects to find at $a$. On input $n+1$ the job calls itself on $n$ and adds $1$. On any other input $x$, including zero, it reads the private cell $d$, calls the worker on $x$ and returns $x$.

Write $P=d mapsto v$ and let $H$ pair the persistent slot handle with a persistent receipt naming $P$. Both procedures can copy $H$. Only the job requires $P$ at entry. This asymmetry lets the job keep $P$ while calling the worker back.

Check both bodies in an arbitrary hypothesis environment, indexing the entries in @groups by worker and job calls. We need only two closed laws about memory operations. Reading $d$ preserves $P$, and taking the slot satisfies the transfer rule of @slot.

*The worker.* Like the traversal library of @traversal, the worker rule of @fig-worker is valid in any hypothesis environment. We use it in the current one and choose $P$ as the hidden assertion in the offer, supplying a receipt from $H$. The pending job contract expects $H sep P$, whereas the offer promises a call with just $P$. Because $H$ is persistent, a copy of $H$ stays inside the proof of the boxed contract while the caller supplies the missing $P$.

The closed compare-and-swap law lifts into the open judgment. On failure the worker returns $unit$, and on success it receives a grant. Agreement identifies the hidden assertion with $P$. The pending contract justifies the call, and the returned $P$ lets the worker rebuild the grant.

#formal(<fig-jobs>)[The mutually recursive worker and job closures with their proposed contracts.][
  #listing(```text
worker(x) = tryRun(a, job, x)
job(n+1)  = 1 + job(n)
job(x)    = load(d) ; worker(x) ; return x
```)
  $ H eqdef always shared sep always(gamma saved P) quad quad Phi(x,y) eqdef pure(y=x) $
  $ &triple(H, worker(x),r. med outcome(Phi,x,r)) \
    &triple(H sep P, job(x),y. med pure(y=x) sep P) $
]

*The job.* At a positive natural input use the sequencing argument of @closure. Otherwise the load preserves $P$. Frame it around the nested call, discard the worker's result and return $x$. The worker contract suffices even without predicting that the slot will be empty on reentry.

*Discharge.* The code table must map each call with captured pair $[a,d]$ to the body just checked. A successful lookup gives the unique physical step required by @groups. With those steps and the two body proofs we obtain closed contracts. Installing the slot never required a proof of either contract.

== From fractional ownership to HeapLang rules <heap>

The memory laws used in @reentry follow from a resource algebra of finite maps and the physical steps of HeapLang. This division follows the generic heap library of Iris @genheap and its treatment of the state interpretation @iris[§7.3].

*The heap resource.* Fix location and value types $L$ and $V$. A heap resource assigns a nonnegative rational share $s(ell,v)$ to each location-value pair and may also carry an exclusive authority over a finite map $h : L fmap V$. Composition adds shares pointwise. Two authorities conflict, and every core is the unit. A resource is valid when there exists a finite map $h$ that agrees with any present authority and satisfies
$ forall ell,v. quad s(ell,v) <= 1 quad "and" quad
  (s(ell,v)>0 ==> h(ell)=v). $
Even without an authority, a single finite map must witness every positive share. Consequently, only finitely many locations carry positive shares, and all positive shares at a given location agree on its value.

Write $ell mapsto_q v$ for a fragment carrying share $q$ at $(ell,v)$ in a designated bank, omitting $q$ when $q=1$ and treating nonpositive $q$ as invalid. For $p,q > 0$, validity and multiplication give the fractional permission laws @frac @bornat
$ ell mapsto_(p+q) v both (ell mapsto_p v) sep (ell mapsto_q v), \
  (ell mapsto_p v) sep (ell mapsto_q u) tack.r pure(v=u and p+q <= 1). $
Any positive share determines the value in the authoritative heap. A full share excludes every positive share at $ell$ in a compatible frame. Agreement excludes other values, and the bound of $1$ excludes another share at $v$. Updating or deleting the binding and its fragment therefore preserves every compatible frame. For allocation, absence from the authoritative heap already excludes every share there. These are purely algebraic facts. Even a program with one physical heap can use a second instance of the algebra for ghost state, as in @clients.

#formal(<fig-heap>)[HeapLang primitive rules. In #rule-name[twp-cas], $v'=u$ when $v=w$ and $v'=v$ otherwise. The comparison returns the value read.][
  #named-rules(
    ("twp-alloc", $emp tack.r twp_msk alloc(v) post(a. med a mapsto v)$),
    ("twp-load", $ell mapsto_q v tack.r twp_msk load(ell) post(r. med pure(r=v) sep ell mapsto_q v)$),
    ("twp-store", $ell mapsto v tack.r twp_msk write(ell,u) post(r. med pure(r=unit) sep ell mapsto u)$),
    ("twp-free", $ell mapsto v tack.r twp_msk free(ell) post(r. med pure(r=unit))$),
    ("twp-cas", $ell mapsto v tack.r twp_msk CAS(ell,w,u) post(r. med pure(r=v) sep ell mapsto v')$),
    ("twp-cas-fail", $v != w$, $ell mapsto_q v tack.r twp_msk CAS(ell,w,u) post(r. med pure(r=v) sep ell mapsto_q v)$),
  )
]

*The machine.* HeapLang uses natural numbers as locations. Values include $unit$, numbers, locations, closures and finite trees of values. A closure pairs a code label with a captured value. Applying it looks up the label, capture and argument in the code table. A missing entry gets stuck. The other instructions provide sequencing, allocation at any absent address, load, store, free, compare-and-swap and fork. Compare-and-swap tests structural equality and returns the old value.

Let $S(h)$ own the heap authority and set $forkpost(v)=emp$. For a non-location $ell$, define $ell mapsto_q v$ to be false. Applying the primitive lifting rule of @rules gives the laws in @fig-heap.

A comparison known to fail needs only a read share. The general rule must also allow a successful write, so it requires full ownership. Both branches of the slot invariant supply it.

== Safety of the two-worker race <race>

The producer in @fig-race allocates both cells before constructing the closures. Both closures can then capture the same pair of addresses. We use procedure names for their code labels.

#theorem[Safety of the race][
  For every finite initial heap $h$ and all values $x,v$, all threads of $race(x,v)$ are safe. Whenever the main thread returns $r$, either $r=unit$ or $r=[x]$.
]

#proof
We use a heap bank and an agreement bank for saved propositions. The two allocations yield full ownership of distinct addresses. After storing the job closure $f$ at $a$, the producer holds $a mapsto f$ and $P=d mapsto v$. Since $P$ has an exact representation, the producer can allocate a fresh receipt $gamma saved P$ by @receipts.

The closure $f$ is distinct from $unit$. Together the three resources establish the occupied branch
$ a mapsto f sep (gamma saved P) sep P. $
#program(<fig-race>, ```text
race(x, v) =
    a := alloc(unit)
    d := alloc(v)
    store(a, closure(job, [a,d]))
    fork(call(closure(worker, [a,d]), x))
    return call(closure(worker, [a,d]), x)
```, [The main thread and its child compete for the same job.])

The generic installer `Store.install` can recover exact representability of $P$ from the receipt alone. It installs a row for this fixed $P$, then hides the witness in $shared$. This is the outer existential of @fig-worker. The variant proved in @receipts would also allow us to hide $P$ inside the occupied branch.

Installation returns $H$. One copy goes to the child, whose postcondition we weaken to $emp$. The parent uses the other copy to obtain $outcome(Phi,x,r)$. On success $r=[y]$ with $y=x$ and we can discard the grant. On failure $r=unit$. The initialization of @atomic-access supplies the empty invariant table and the heap authority for $h$. Pool adequacy (@adequacy) gives the result.
#qed

*Simultaneous outcomes.* The worker postcondition says more than the safety theorem reveals. With the matching receipt and both outcomes we have
$ &always(gamma saved (d mapsto v)) sep outcome(Phi,x,r) sep outcome(Psi,x,s) \
   &quad tack.r pure(r=unit or s=unit). $
Two successful outcomes would supply two grants, and agreement with the receipt would show that both resources satisfy $d mapsto v$. Owning two full shares of $d$ simultaneously contradicts heap validity.

This implication requires both outcomes *at once*. The proof of @fig-race discarded the child's outcome to meet the fork postcondition $emp$. Adequacy guarantees safety for every thread, yet observes only the main thread's return value. The bounded tests in @checking can inspect both results in a particular execution.

== The worker proof in Lean <mechanization>

The proof in @fig-lean implements @fig-worker for any slot `b` and key `k`.

The phrase `using [Hs]` passes just the slot handle to the comparison. The offer `Hoffer` stays in the proof context until the successful branch needs it. The proof sees the public transfer rule and receipt agreement. It never unfolds the invariant.

The single parameter `[LogicFor w]` determines the environment of @hypotheses both inside `offer` and in the concluding `WP`.

== Linking the slot with a lock and a recursive reference <linked>

The linked program uses a single code table for the recursive copier, a procedure called through a reference, a spin lock and the reentrant slot. All four libraries can be instantiated in a model containing just the two user-resource banks of @race.

#program(<fig-lean>, ```lean
theorem tryRun_spec [LogicFor w] (Φ : Val → Val → A)
    (k : b.Key) (a f x : Val) :
    b.shared k a f ∗ offer (b.names k) f Φ ⊢
      WP (tryRun a f x) { r => outcome b k (Φ x) r } := by
  unfold tryRun
  iintro ⟨Hs,Hoffer⟩
  wp_apply (b.take k a f) using [Hs] as seen H
  by_cases h : seen = f
```, [The worker rule in Lean, showing the proof up to the case split on the comparison.])

*The critical section.* The parent allocates a lock and a data cell, then forks a competitor. Under the lock each thread reads the cell, copies its contents and writes the copy back. For cell ownership $P$ and critical section $e$, the protected resource is
$ P sep always triple(P,e,P). $
The formula represents $P$ alone. The persistent conversion in @fig-storage supplies the contract. Acquisition yields both, running $e$ returns $P$, and the contract remains available for release. Its proof uses the HeapLang version of @traversal with the recursive copier as callback.

*Landin's knot.* The parent allocates a reference containing a closure that captures that very reference. On zero the closure returns zero. On $n+1$ it reads the reference and invokes the stored closure on $next(n)$ for an arbitrary $next : NN -> NN$. An invariant identifies the closure. Its pending contract justifies the recursive call. Any returned value is zero. For $next(n)=n+1$, a positive input makes the call diverge while satisfying that contract.

*The final race.* If the knot returns, its result initializes the private cell in @fig-race. If its own worker returns, the parent passes the result to the copier. There is no join. Both children may still be running when the parent finishes.

#theorem[Safety of the linked program][
  For every finite initial heap, initial datum, function $next$, natural input to the knot and job argument $x$, all threads are safe. If the main thread returns, it returns $unit$ or $[x]$.
]

#proof
The lock phase, the knot and the race each have precondition $emp$. Sequencing them by #rule-name[wp-bind] in @fig-wp-rules preserves the result disjunction of @race, and the copier returns its argument unchanged. The fork rules already account for both children, so @adequacy yields safety of the entire pool.
#qed
