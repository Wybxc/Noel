#import "layout.typ": *
#import "symbols.typ": *

= A reentrant worker in HeapLang <linking>
#let call = instr("call")
#let closure = instr("closure")
#let fork = instr("fork")
#let row = logic("row")
#let grant = logic("grant")
#let alloc = instr("alloc")
#let free = instr("free")
#let write = instr("store")
#let race = instr("race")
#let next = math.upright("next")
#let forkpost = $Phi_"f"$
#let run = instr("tryRun")

Two workers compete for a job. Whichever worker claims it must also acquire the resources the job requires. The producer would like to distribute access to the job and its specification independently, without revealing which resources it needs. There is one further complication. The job may call the worker back before returning.

We use HeapLang, the small concurrent language of our Lean development. Locations are natural numbers, and values include $unit$, numbers, locations, closures and finite trees of values. A closure consists of a code label and a captured value. A call looks up the label, capture and argument in a code table $rho$. A successful lookup takes the machine into the body. A missing entry gets stuck. The language also provides sequencing, allocation at any absent address, load, store, free, compare-and-swap and fork. Compare-and-swap tests structural equality and returns the old value.

== Job acquisition and resource transfer <slot>

A producer stores a closure $f$ at address $a$ and gives each worker the pair $(a,f)$. Each worker executes the procedure in @fig-slot with its own argument $x$. We require $f != unit$, since $unit$ represents an empty slot.

The compare-and-swap attempts to remove the job by replacing $f$ with $unit$. The old contents tell the worker whether it succeeded. A successful worker invokes the closure it has removed and wraps the result $y$ in a singleton $[y]$. This distinguishes a successful invocation returning $unit$ from an unsuccessful attempt to claim the job.

Suppose invoking $f$ requires $P=d mapsto v$, full ownership of a private cell. If the producer were to give $P$ to either worker in advance, the other would be unable to justify the invocation should it win the race. The producer defers the choice by placing both cells in one invariant.
$ I eqdef (a mapsto f sep P) or a mapsto unit. $
The occupied branch owns both the slot and the resources required by the job. The empty branch owns the slot alone.

#program(<fig-slot>, ```text
tryRun(a, f, x) =
    seen := CAS(a, f, unit)
    if seen = f then
        y := seen(x)
        return [y]
    else return unit
```, [Claiming the job $f != unit$ in slot $a$. The comparison returns the old contents. Only the worker that removes $f$ calls it.])

A worker opens the invariant for the compare-and-swap. In the occupied branch, the instruction succeeds, replacing $a mapsto f$ with $a mapsto unit$ while leaving $P$ untouched. The worker can restore the invariant through the empty branch and retain $P$ for its own use. In the empty branch, the comparison fails and the worker returns the slot unchanged.
$ a mapsto unit sep P tack.r I sep P, quad quad a mapsto unit tack.r I sep emp. $
The key point is that the invariant is closed again before we run any code supplied by the producer.

Each worker holds the persistent handle $inv(I,ns)$. Suppose $ns^arrow.t subset.eq msk$ and write $msf=rest$. By #rule-name[inv-access] in @fig-inv-rules, a worker obtains
$ inv(I,ns) tack.r fupd(msk,msf) (I sep (I wand fupd(msf,msk) emp)). $
At the smaller mask, #rule-name[heap-cas-suc] and #rule-name[heap-cas-fail] of @fig-heap give the following specifications. The return value $r$ is the old content of the cell.
$ &tack.r triple(a mapsto f sep P,CAS(a,f,unit),r. med pure(r=f) sep a mapsto unit sep P,msf) \
  &tack.r triple(a mapsto unit,CAS(a,f,unit),r. med pure(r=unit) sep a mapsto unit,msf) $
In both cases we can give the empty branch of $I$ to the closing wand and restore $msk$. Since compare-and-swap is physically atomic, #rule-name[wp-atomic] of @fig-wp-rules combines the opening update, the instruction and the closing update into a single specification at the original mask. The callback itself may take arbitrarily many steps.

As in XCAP's treatment of embedded code pointers @xcap, we can justify the indirect call using just the closure's contract. For a precondition $P$ and result family $Phi$, the producer supplies the reusable specification
$ forall x. med triple(P, f(x), y. med Phi(x,y) sep P). $
Once a worker has successfully removed the closure, it specializes the contract to its own argument $x$, removes the box by #rule-name[box-elim] and supplies $P$ by #rule-name[wand-elim].
$ (forall z. med triple(P,f(z),y. med Phi(z,y) sep P)) sep P
   tack.r wp f(x) post(y. med Phi(x,y) sep P). $
Both workers can retain the family by #rule-name[box-forall], even when $P$ describes exclusive ownership. Only the winner gets $P$ from the slot.

== Independently hidden callback preconditions <naming>

So far the worker has known that the slot supplies exactly the precondition required by the callback. We could hide this precondition from the worker and retain the connection. Writing $S(P)$ for the slot handle and $T(P,Phi)$ for the reusable contract, the producer could supply
$ exists P. med S(P) sep T(P,Phi). $
This interface suffices for the worker. After unpacking the existential, it can reason about the two components independently, as long as it retains their common witness. At no point does it need to know the definition of $P$.

#formal(<fig-worker>)[The worker contract at a fixed address $a$, closure $f$ and name $gamma$. All triples and the final $wp$ use the same arbitrary hypothesis environment $hyps$.][
  *Slot invariant and resource transferred on success*
  $ row(P) &eqdef (a mapsto f sep (gamma saved P) sep P) or a mapsto unit \
    grant &eqdef exists Q. med (gamma saved Q) sep Q $
  *Independently distributed assertions*
  $ shared &eqdef pure(f != unit) sep exists P. med inv(row(P),ns) \
    offer(Phi) &eqdef exists P. med always (gamma saved P) sep \
      &quad (forall x. med triple(P,f(x),y. med Phi(x,y) sep P)) $
  *Worker postcondition*
  $ outcome(Phi,x,r) eqdef pure(r = unit) or
    (exists y. med pure(r=[y]) sep Phi(x,y) sep grant) $
  #named-rules(
    ("worker-run", $shared sep offer(Phi) tack.r wp^hyps run(a,f,x) post(r. med outcome(Phi,x,r))$),
  )
]

We would also like to distribute the slot handle before establishing the callback contract, or to offer different clients different guarantees $Phi$ for the same job without changing the slot. If the slot and the offer hide their assertions independently, the worker obtains resources satisfying some $Q$ while its callback contract expects some $P$. Knowing that both interfaces concern the closure $f$ does not establish equality of these assertions. One specification of $f$ might require a single cell and another might require an entire data structure.

The producer connects the two interfaces using the saved propositions of @receipts. For an exactly representable $P$, #rule-name[saved-alloc] provides a fresh name $gamma$. By #rule-name[saved-persist], the producer can place one copy of $gamma saved P$ in the occupied branch and another in the callback offer.

In @fig-worker, the producer fixes $P$ when installing $row(P)$ and hides this choice through an existential *outside* the invariant. The offer contains a separate existential. Establishing a stronger result guarantee $Phi$ requires proving a new offer, without having to modify the existing slot.

We prove #rule-name[worker-run] in two stages. The comparison argument of @slot transfers $grant$ to the successful worker. This part of the proof is closed. By #rule-name[open-known] the resulting specification is available under $hyps$, and #rule-name[open-cut] connects it to the branch that uses the returned value. Unpacking both this package and the offer leaves the callback contract together with
$ always (gamma saved P) sep (gamma saved Q) sep Q. $
By #rule-name[saved-agree] we have $P=Q$, so #rule-name[eq-subst] identifies the transferred resource as the input required by the callback.

The worker now invokes the callback under $hyps$. A second use of #rule-name[open-cut] supplies a continuation that packages the returned $P$ with its saved proposition to reestablish $grant$. On failure, it simply returns $unit$. The proof uses only the resource-transfer property of the slot and the agreement law for the common name. @mechanization reuses the proof for any slot providing this interface.

== Mutual recursion between worker and callback <reentry>

It remains to prove the callback contract. In @fig-jobs the two closures capture the same pair $[a,d]$ of addresses. The worker reconstructs the job closure $f$ expected at $a$. On a positive natural input $n+1$, the job invokes itself on $n$ and adds $1$ to the result. On any other input $x$, including zero, it reads the private cell, invokes the worker and returns $x$.

For this recursive group, we assume that the code table contains entries for both procedures with the captured pair $[a,d]$. Each corresponding application takes a unique, state-preserving step into the indicated body without creating any child threads. These are the operational premises of the derived rule in @groups.

#formal(<fig-jobs>)[The worker and its job are mutually recursive. Here $f=job$ in @fig-worker. The first matching clause applies.][
  #listing(```text
worker(x) = tryRun(a, job, x)
job(n+1)  = 1 + job(n)
job(x)    = load(d) ; worker(x) ; return x
```)
  $ P eqdef d mapsto v quad quad H eqdef always shared sep always(gamma saved P) quad quad Phi(x,y) eqdef pure(y=x) $
  $ &triple(H, worker(x),r. med outcome(Phi,x,r)) \
    &triple(H sep P, job(x),y. med pure(y=x) sep P) $
]

Write $P=d mapsto v$ and take $H$ as in @fig-jobs. Both procedures can retain the slot handle and the saved proposition in $H$. Only the job requires ownership of $P$ at entry, allowing it to keep that ownership while invoking the worker.

In this particular program the nested call is predictable. Since the successful comparison clears the slot and no instruction subsequently refills it, the nested worker finds an empty slot. The worker contract hides this fact. We can use the same contract for both calls.

We verify both bodies under an arbitrary hypothesis environment, indexing the recursive specifications of @groups by worker and job calls. We need only two closed laws for the memory operations. Reading the private cell preserves $P$, and the comparison on the slot either transfers the protected resources or leaves the worker without a job.

*Worker verification.* The body premise of #rule-name[rec-group] supplies a family of triples for all worker and job calls. To apply #rule-name[worker-run] we need an offer in that very environment. Choose $P$ as its hidden precondition and take a copy of the saved proposition from $H$. The job triple takes $H sep P$ as input, while the triple inside the offer takes only $P$. We can supply the missing $H$ from the persistent context. In particular, the proof can introduce the box of each offered triple by #rule-name[box-intro] before it receives the private cell.

The comparison in the worker uses #rule-name[open-known]. The job contract comes from the recursive family. A rule demanding a completed job contract would force us to finish the recursive proof before we could apply the worker theorem in that proof.

*Callback verification.* For $n+1$, #rule-name[open-cut] composes the proposed call on $n$ with the increment of its result. On other inputs, we use #rule-name[open-known] for the load. The worker requires only $H$, so #rule-name[open-frame] lets the job keep $P$ across the nested call. The job discards the worker's result and returns $x$ by #rule-name[open-return].

*Discharge of assumptions.* Each code lookup for the captured pair $[a,d]$ gives a unique, state-preserving transition to the corresponding body with no new threads. This is the first premise of #rule-name[rec-group]. The body proofs give the second, so the two triples of @fig-jobs now hold in the closed logic. The slot installer needs the cell and its receipt, and never asks for a representation of a recursive specification.

== Fractional heap ownership and memory rules <heap>

The two memory rules used in @reentry follow from a resource algebra representing heap ownership and the physical transition rules of HeapLang. As in the generic heap library of Iris @genheap and its state interpretation @iris[§7.3], the algebra accounts for the agreement between the physical heap and the fragments held by individual threads.

#formal(<fig-heap>)[HeapLang rules for $0 < q <= 1$. Read $bothwp$ uniformly as $wp$ or $twp$. A lookup $rho(k,z,x)=e$ enters the body $e$ of the closure with label $k$ and capture $z$. Spawned threads have postcondition $emp$.][
  #named-rules(
    [*Calls and threads*],
    ("heap-call", $rho(k,z,x)=e$,
      $bothwp_msk e post(Phi) tack.r bothwp_msk call(closure(k,z),x) post(Phi)$),
    ("heap-fork", $bothwp_top e post(v. med emp) sep Phi(unit)
      tack.r bothwp_msk fork(e) post(Phi)$),
    [*Allocation, access and deallocation*],
    ("heap-alloc", $(forall ell. med ell mapsto v wand Phi(ell))
      tack.r bothwp_msk alloc(v) post(Phi)$),
    ("heap-load", $ell mapsto_q v sep (ell mapsto_q v wand Phi(v))
      tack.r bothwp_msk load(ell) post(Phi)$),
    ("heap-store", $ell mapsto v sep (ell mapsto u wand Phi(unit))
      tack.r bothwp_msk write(ell,u) post(Phi)$),
    ("heap-free", $ell mapsto v sep Phi(unit) tack.r bothwp_msk free(ell) post(Phi)$),
    [*Compare-and-swap*],
    ("heap-cas-suc", $ell mapsto v sep (ell mapsto u wand Phi(v))
      tack.r bothwp_msk CAS(ell,v,u) post(Phi)$),
    ("heap-cas-fail", $v != w$,
      $ell mapsto_q v sep (ell mapsto_q v wand Phi(v))
      tack.r bothwp_msk CAS(ell,w,u) post(Phi)$),
  )
]

*The heap algebra.* Fix location and value types $L$ and $V$. A heap resource assigns a nonnegative rational share $s(ell,v)$ to each location-value pair and may also carry an exclusive authority over a finite map $h : L fmap V$. Composition adds shares pointwise, two authorities conflict, and every core is the unit. Validity requires the existence of a finite map $h$ that agrees with any present authority and satisfies
$ forall ell,v. quad s(ell,v) <= 1 quad "and" quad
  (s(ell,v)>0 ==> h(ell)=v). $
Even in the absence of an authority, all positive shares must be compatible with a single finite map. This ensures finite support in the locations and agreement on the value associated with each location.

Fix a ghost name $gamma$ for the heap. Write $ell mapsto_q v$ for ownership at $gamma$ of a fragment carrying share $q$ at $(ell,v)$. We omit $q$ when $q=1$ and treat nonpositive $q$ as invalid. In particular, the cell of @assertions now has the form $d mapsto v = ghost(a_v,gamma)$. For $p,q > 0$, composition and validity give the usual fractional permission laws @frac @bornat.
$ ell mapsto_(p+q) v both (ell mapsto_p v) sep (ell mapsto_q v), \
  (ell mapsto_p v) sep (ell mapsto_q u) tack.r pure(v=u and p+q <= 1). $
Any positive share determines the value at the corresponding location in the authoritative heap. With a full share at $ell$, every compatible frame must lack positive shares at that location. Agreement excludes other values, and the upper bound of $1$ excludes further ownership of the same value. We can therefore update or delete the binding together with its fragment without violating compatibility with the frame. For allocation, the absence of the location from the authority already rules out any compatible shares at that location. These algebraic properties are independent of the execution semantics, so the same algebra can also serve as a ghost-state bank, as in @clients.

Let $S(h)$ own the heap authority and set $forkpost(v)=emp$. For a non-location $ell$, define $ell mapsto_q v$ to be false. The algebraic properties above provide the frame-preserving updates required to lift the transitions of the primitive instructions using @rules. To obtain the form of the rules in @fig-heap, frame a continuation through each primitive specification by #rule-name[wp-post-frame]. For #rule-name[heap-load], the primitive load returns $r$ with $pure(r=v) sep (ell mapsto_q v)$. A continuation $ell mapsto_q v wand Phi(v)$ consumes the returned share to establish $Phi(r)$. For #rule-name[heap-store] the continuation receives ownership of the updated cell. Rule #rule-name[heap-free] consumes the cell outright. In #rule-name[heap-alloc] the continuation must work for every location the machine might choose.

The continuation style follows Iris @iris[Fig. 13]. The code-table step gives #rule-name[heap-call] by #rule-name[wp-pure]. To derive #rule-name[heap-fork], give the child its program judgment by #rule-name[wp-fork] and frame $Phi(unit)$ for the parent. Both rules apply to either correctness judgment.

A comparison known to fail needs only a read share. With full ownership, the general comparison of $v$ against $w$ leaves $ell mapsto u$ if $v=w$ and $ell mapsto v$ otherwise. Both #rule-name[heap-cas-suc] and #rule-name[heap-cas-fail] return the old value $v$. This explains how the two branches in @slot identify the winner.

== Safety of both workers and the main thread's result <race>

To run the two workers from an arbitrary initial heap, the producer first allocates the slot and the private cell. It then constructs the closures using their shared captured pair of addresses, places the job in the slot and starts a worker in each thread, as shown in @fig-race.

#program(<fig-race>, ```text
race(x, v) =
    a := alloc(unit)
    d := alloc(v)
    store(a, closure(job, [a,d]))
    fork(call(closure(worker, [a,d]), x))
    return call(closure(worker, [a,d]), x)
```, [Two workers compete for the job in slot $a$ with private cell $d$.])

#theorem[Safety of the race][
  For every finite initial heap $h$ and all values $x,v$, all threads of $race(x,v)$ are safe. Whenever the main thread returns $r$, either $r=unit$ or $r=[x]$.
]

#proof
We use a model containing a heap bank and an agreement bank for saved propositions. Two uses of #rule-name[heap-alloc] give full ownership of distinct addresses. After storing the job closure $f$ at $a$, the producer holds $a mapsto f$ and $P=d mapsto v$. Since $store(P,emp)$ holds, #rule-name[saved-alloc] lets the producer allocate a fresh name $gamma$ with $gamma saved P$.

The closure $f$ is distinct from $unit$, and the producer has all the resources required by the occupied branch.
$ a mapsto f sep (gamma saved P) sep P. $
The installer `Store.install` first applies #rule-name[saved-exact] to obtain $store(P,emp)$. The saved assertion $gamma saved P$ has an exact formula of its own (@receipts). Composing these two representations with those for the slot contents gives $store(row(P),emp)$. Hence the row is representable under the occupied branch as well. That branch also entails $row(P)$, so #rule-name[inv-alloc] applies. The installer then hides the witness as in @fig-worker. We consider another placement of this existential in @hidden.

Installation gives the producer $H$, which it shares between the main thread and its child. For #rule-name[heap-fork], the child satisfies the fork postcondition $emp$ by weakening its worker postcondition. In the parent, the worker contract establishes $outcome(Phi,x,r)$. A failed attempt returns $r=unit$. A successful one returns $r=[y]$ with $y=x$, and we may discard the ownership returned by the job. Take $phi(r)$ to mean $r=unit or r=[x]$. The empty invariant table and the heap authority for $h$ supply the initial resources (@invariants). With the closed program proof this gives $init(wp,race(x,v),h,phi)$. The safety theorem of @adequacy yields the result.
#qed

*Incompatibility of two success postconditions.* Suppose we retained both outcomes along with the producer's saved proposition. We could then prove
$ &always(gamma saved (d mapsto v)) sep outcome(Phi,x,r) sep outcome(Psi,x,s) \
   &quad tack.r pure(r=unit or s=unit). $
If both workers reported success, their outcomes would each contain a resource package with a saved proposition. Agreement at $gamma$ would identify both hidden assertions as $d mapsto v$. This would require two simultaneous full shares of the same cell, contradicting heap validity.

This implication requires both outcomes *at once*. In proving the safety theorem we discarded the child's outcome by affineness (@assertions) to meet the fork postcondition $emp$. Adequacy guarantees safety for every thread but observes only the main thread's return value. The bounded tests in @checking can inspect both results in a particular execution.

== Existential quantification inside the slot invariant <hidden>

The producer in @race installs a row for one fixed $P$, then hides that choice. Saved propositions certify exactness of $P$. Neither the installer nor the client needs a formula for the callback contract itself.

Now move the existential *inside* the invariant. Write the occupied branch as
$ R(P) eqdef a mapsto f sep (gamma saved P) sep P. $
The invariant then contains $exists P. med R(P)$ as its occupied alternative, alongside $a mapsto unit$. Even if the producer initially establishes $R(P_0)$ for a particular assertion $P_0$, an exact representation of that assertion alone does not give a representation of the entire existential. The formula language does not have a general binder over semantic assertions.

Here we can use the saved proposition from the producer as support for a representation. Under that support, the assertion with a hidden witness is equivalent to the branch instantiated at the chosen witness.
$ always (gamma saved P_0) tack.r always ((exists P. med R(P)) wandboth R(P_0)). $
For the forward conversion, unpack the existential to obtain $R(P)$ for some $P$. Agreement with the claim retained by the producer gives $P=P_0$ and hence $R(P_0)$. The reverse conversion simply introduces the existential with witness $P_0$. Both conversions require only the persistent saved proposition as supporting evidence, so they hold under the box.

The producer's saved proposition additionally certifies an exact representation of $P_0$. Together with formulas for $a mapsto f$ and $gamma saved P_0$, this provides an exact description of $R(P_0)$. The persistent conversion allows the same description to represent the existential under the producer's assumption. Combining it with a formula for the empty branch represents the entire invariant. The producer must still supply $R(P_0)$ to install it.

The shared name lets us represent this particular existential without extending the grammar. We used no general law for moving a quantifier through an invariant. @checking gives the Lean proof.

== Worker verification in Lean <mechanization>

The Lean implementation separates the verification of the worker from the concrete representation of the slot. The theorem in @fig-lean establishes the worker rule of @fig-worker for any slot `b` and key `k` that supply the required interface.

#formal(<fig-lean>)[Calling a job under recursive assumptions. Excerpts from the Lean proofs.][
  #grid(columns: (auto,), align: left, row-gutter: 0.6em,
    [*Claiming the slot in `tryRun_spec`*],
    listing(```lean
theorem tryRun_spec [LogicFor w] (Φ : Val → Val → A)
    (k : b.Key) (a f x : Val) :
    b.shared k a f ∗ offer (b.names k) f Φ ⊢
      WP (tryRun a f x) { r => outcome b k (Φ x) r } := by
  unfold tryRun
  iintro ⟨Hs,Hoffer⟩
  wp_apply (b.take k a f) using [Hs] as seen H
  by_cases h : seen = f
  · rw [ite_eq_left h,h]
    isimp only [claimed, h, ite_true] at H
    wp_apply (invoke b.toNaming Φ k f x) using [Hoffer H] as v H
```),
    [*Using agreement to call the job in `invoke`*],
    listing(```lean
  iintro ⟨⟨%P,#Hname,#Hjob⟩,%Q,Hreceipt,Hdata⟩
  ihave Hagree := b.agree k P Q $$ [$Hname $Hreceipt]
  icases Hagree with %eq
  subst Q
  wp_apply Hjob using [Hdata] as v ⟨HΦ,Hdata⟩
  iframe
  iexists P
  iframe ∗ #
```),
    [*Supplying a recursive callback in `checkBody`*],
    listing(```lean
  | worker x =>
    rw [pre,post,body]
    iintro ⟨#IH,#Hs,#Hname⟩
    iapply (tryRun_spec b echo k a (target tag a d) x)
    iframe #
    iexists P
    iframe #
    iintro %y
    imodintro
    iintro HP
    wp_apply IH $$ %(Request.job y) using [HP] as v H
    iexact H
```),
  )
]

In the first excerpt, `using [Hs]` supplies only the shared-slot handle to `b.take`. The offer `Hoffer` is retained until the outcome of the comparison is known. In the successful branch, `invoke` receives both the offer and the package of resources transferred by the slot. The proof never unfolds the invariant.

In `invoke`, unpacking the offer and the transferred package, called `grant` in Lean, introduces the independent assertions `P` and `Q`. At this point the resource proof `Hdata` satisfies the latter, whereas the callback contract `Hjob` requires the former. The application of `b.agree` combines the two saved propositions under the common name. After `subst Q` identifies their assertions, `Hdata` can be supplied directly to `Hjob`. The final lines rebuild the resource package from the callback's postcondition.

In the third excerpt, we construct the callback offer itself while proving the worker body under recursive assumptions. The persistent hypothesis `IH` supplies the proposed specifications of the recursive group. Having chosen the hidden assertion and provided its saved proposition, the proof fixes the argument with `iintro %y`. At `imodintro` only persistent resources are needed. The subsequent `iintro HP` receives the resource required for this particular call. The final `wp_apply` selects the job specification from `IH` and invokes it using this resource.

The parameter `[LogicFor w]` in `tryRun_spec` determines the hypothesis environment of @hypotheses both in the contract inside `offer` and in the concluding `WP`. Consequently, the worker proof does not need to know whether the supplied job contract has already been established or is pending discharge. Its caller selects a common environment for both judgments, with no instance defaulting silently to a closed judgment (@checking).

== Safety of the linked HeapLang program <linked>

#block(breakable: false)[
  Finally, we verify a linked program with a common code table for the recursive copier, a procedure invoked through a reference, a spin lock and the reentrant worker. All four libraries can be instantiated in a model containing only the two user-resource banks of @race.
]

*The critical section.* The parent allocates a lock and a data cell, then forks a competitor. Within the critical section, each thread reads the cell, copies its contents and writes the copy back. For cell ownership $P$ and critical section $e$, the lock protects the assertion
$ P sep triple(P,e,P). $
Only $P$ is represented by the stored formula. The persistent conversion of @fig-storage supplies the contract upon acquisition. Running $e$ restores $P$, and the contract remains available for release. The proof of the critical section uses the HeapLang version of the traversal theorem of @traversal with the recursive copier as its callback.

*Landin's knot.* The parent allocates a reference containing a closure that captures the reference itself. The closure returns zero on input zero. On input $n+1$, it reads the reference and invokes the stored closure on $next(n)$, for an arbitrary function $next : NN -> NN$. An invariant allows the proof to identify the closure obtained from the reference, and an open recursive specification justifies its invocation. If the procedure returns, its result is zero. In particular, choosing $next(n)=n+1$ causes divergence on positive inputs without violating the partial specification.

*The final race.* If the invocation through the recursive reference returns, its result is used to initialize the private cell of @fig-race. The parent passes its own worker's result to the copier when that worker returns. Neither of the two forked children is joined, so both may still be executing when the parent finishes.

#theorem[Safety of the linked program][
  For every finite initial heap, initial datum, function $next$, natural input to the knot and job argument $x$, all threads are safe. If the main thread returns, it returns $unit$ or $[x]$.
]

#proof
The lock phase, the knot and the race each have precondition $emp$. Sequencing these phases by #rule-name[wp-bind] of @fig-wp-rules preserves the result disjunction established in @race, since the copier returns its argument unchanged. The fork rules account for the obligations of both child threads, and the adequacy theorem of @adequacy establishes safety of the entire pool.
#qed

The linked program uses one fixed signature throughout. In the slot, the producer can install the invariant before a proof of the job contract exists. Later, at the point of invocation, agreement tells the worker that it owns what the job needs. The open proof tells it what the job will do with those resources if it returns.
