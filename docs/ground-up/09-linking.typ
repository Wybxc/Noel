#import "layout.typ": *
#import "symbols.typ": *

= A reentrant worker in HeapLang <linking>
#let alloc = instr("alloc")
#let free = instr("free")
#let write = instr("store")
#let race = instr("race")
#let next = math.upright("next")
#let forkpost = $Phi_"f"$

When the job calls the worker back, the job still owns the private cell. Yet the worker needed that cell to invoke the job in the first place. To verify both calls, we have to follow ownership across the two procedure boundaries.

== Mutual recursion between a worker and its job <reentry>

The two HeapLang closures in @fig-jobs share an environment. The job $f$ captures the address $a$ of the slot and the address $d$ of its private cell. By capturing the same pair $[a,d]$, the worker can reconstruct the closure $f$ it expects to find in the slot. On a positive natural number $n+1$, the job recurses on the predecessor $n$ and adds $1$ to the result. On every other input $x$, including zero, it reads $d$, calls the worker on $x$, and returns $x$. Its contract says that any result must equal the original input.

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

The preconditions in @fig-jobs resolve this apparent difficulty. Write $P=d mapsto v$ for ownership of the private cell, and let $H$ pair a persistent handle to the shared slot with a persistent receipt naming $P$. Both procedures may duplicate and use $H$ as often as they wish, but only the job requires $P$ at entry. It can therefore call the worker while keeping $P$ in hand. The worker, starting from $H$ alone, receives $P$ from the slot only on a successful comparison, precisely when it needs to call the job.

Let us check the two bodies under the proposed specifications. We take the index of @groups to range over the disjoint union of worker and job inputs. For now we assume a load preserves ownership of the cell and that the slot implements the comparison rule of @slot. We derive the underlying heap rules in @heap.

*The worker body.* To apply the abstract worker rule of @fig-worker, the worker must supply an offer. It chooses $P$ as the hidden assertion and hands over a copy of the receipt from $H$. The pending job specification requires $H sep P$, whereas the boxed contract in the offer allows the caller to supply just $P$. Since $H$ is persistent, we can keep a copy inside the proof of the boxed contract. When the caller supplies $P$, that copy completes the precondition.

The rest of the proof is the comparison argument from @slot. If the comparison fails, the worker simply returns $unit$. If it succeeds, the worker restores the empty branch of the invariant and retains a grant, which pairs a receipt with an actual resource. Agreement identifies the assertion hidden by the slot with $P$, so we know that the resource in the grant satisfies $P$. The pending job contract now justifies the call, and its postcondition hands back a resource satisfying $P$ alongside the returned value so the worker can package the grant again.

*The job body.* At a positive natural input, the sequencing argument of @closure carries the proof. The recursive call returns the predecessor together with $P$, and incrementing that result restores the original input. In the other branch, reading $d$ preserves $P$. Since the nested worker requires only $H$, we frame $P$ around the entire call, discard the worker's return value, and return $x$. The nested worker in the race of @race will find the slot empty. The proof works without having to predict what it sees.

To turn these body checks into closed specifications, we assign label $3$ to the job and label $4$ to the worker in the code table. With the captured pair $[a,d]$, each call takes a single step to the body we just verified. Those two lookups discharge the operational premises of @groups. The receipt identifies the precondition. The call steps justify discharging the assumptions under which we used it.

== From fractional ownership to HeapLang rules <heap>

We still owe the two heap facts used in this proof. Reading a cell leaves permission to read it again, while owning the entire cell permits changing its contents. Following the separation between the generic heap library in Iris @genheap and the interpretation of physical state @iris[§7.3], we first build those two facts inside a resource algebra of finite maps and then connect the algebra to the physical steps of HeapLang.

*The heap resource.* Fix location and value types $L$ and $V$. A heap resource records a nonnegative rational share $s(ell,v)$ for each location and value. It may also carry an exclusive authority over a finite map $h : L fmap V$. Multiplication combines authorities and adds shares pointwise. Two authorities conflict, and every core is the unit. A resource is valid when there exists a finite map $h$ that agrees with the authority, if one is present, and satisfies

$ forall ell,v. quad s(ell,v) <= 1 quad "and" quad
  (s(ell,v)>0 ==> h(ell)=v). $

Even without an authority, a single finite map must witness every positive share. As a consequence, only finitely many locations can carry positive shares, and all positive shares at a given location must agree on its value.

Write $ell mapsto_q v$ for ownership of a fragment carrying share $q$ at $(ell,v)$ in a designated bank, omitting the subscript when $q=1$. A nonpositive $q$ denotes an invalid fragment. For $p,q > 0$, validity and multiplication yield the familiar laws of fractional permissions @frac @bornat.

$ ell mapsto_(p+q) v both (ell mapsto_p v) sep (ell mapsto_q v), \
  (ell mapsto_p v) sep (ell mapsto_q u) tack.r pure(v=u and p+q <= 1). $

Any positive valid share suffices to identify a binding in the authoritative heap. A full share permits us to change or remove the binding. Consider a frame compatible with the authority and a full share at $(ell,v)$. Agreement rules out any positive share at a different value, and the upper bound of $1$ rules out any further positive share at $v$. The frame therefore imposes no constraint at $ell$, so updating or deleting $ell$ in both the authority and the fragment preserves every frame. Allocation works for a simpler reason. The absence of $ell$ from the authoritative map already excludes all positive shares there. Since these updates refer only to resources, even a program with one physical heap can use a second instance of the algebra. We will use one to record the workers' contributions to the counter in @clients.

*The machine and its primitive laws.* HeapLang takes the natural numbers as locations. Its values are $unit$, numbers, locations, closures, and finite trees of values, where a closure pairs a numeric label with a captured value. Given a label, a captured value, and an argument, a code table may supply a body. A successful lookup takes one physical step to that body, whereas calling a missing entry gets stuck. Sequencing passes the value of one expression to its continuation. The remaining instructions allocate, load, store, free, compare-and-swap, or fork a thread. Allocation may choose any absent location, and compare-and-swap tests structural equality while returning the old value.

To lift these steps into the logic, we let the state interpretation $S(h)$ own the heap authority and set the child postcondition to $forkpost(v) = emp$. A points-to assertion whose left operand is not an address is false. Under these choices, the lifting rule of @rules yields the primitive laws in @fig-heap.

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

Each law reflects the algebra underneath. For a load, a positive share together with the authority establishes that the physical heap contains the expected binding. For allocation, a finite heap always leaves an address available, and the update applies to whichever fresh address the machine selects. Compare-and-swap sharpens the contrast between reading and writing. When the comparison is known to fail, the instruction needs only the fractional permission of a load. The general rule, which must also cover a successful write, requires the full share. Both branches of the slot invariant provide that full share.

== Safety of the two-worker race <race>

With closed specifications for both procedures and the HeapLang laws in place, the producer can start two workers against the same slot. In @fig-race it allocates the slot and the private cell before constructing either closure, so both closures capture the same pair of fresh addresses. The code table carries the entries of @reentry.

#program(<fig-race>, ```text
race(x, v) =
    a := alloc(unit)
    d := alloc(v)
    store(a, closure(3, [a,d]))
    fork(call(closure(4, [a,d]), x))
    return call(closure(4, [a,d]), x)
```, [The main thread and its child compete for the same job.])

#theorem[Safety of the race][
  For every finite initial heap $h$ and all values $x,v$, all threads of $race(x,v)$ are safe. Whenever the main thread returns $r$, either $r=unit$ or $r=[x]$.
]

#proof
We instantiate the logic with a heap bank and an agreement bank for saved propositions. The two allocations produce full ownership of distinct addresses. After storing the job closure $f$ at $a$, the producer holds $a mapsto f$ together with $P = d mapsto v$. Because the cell assertion has an exact representation, @receipts lets the producer allocate a fresh receipt $gamma saved P$.

To install the slot invariant, the producer must justify both the initial state of the invariant and the representation of its body. The occupied branch is

$ a mapsto f sep (gamma saved P) sep P. $

The receipt itself carries evidence that $P$ has an exact representation, so the producer can justify storing the hidden precondition in this branch as well. Allocating the invariant leaves the producer with $H = always shared sep always(gamma saved P)$. Both workers can now start from $H$ even though neither yet owns the private cell.

The producer hands one copy of $H$ to the child thread. Weakening the worker specification from @reentry to the child postcondition $emp$ satisfies the fork rule. Running the parent with the other copy yields $outcome(Phi,x,r)$. On success, the returned value $y$ satisfies $y=x$ and we discard the accompanying grant. On failure, $r=unit$. Initialization as in @atomic-access supplies the empty invariant table and the heap authority for $h$, so the pool adequacy theorem of @adequacy completes the proof.
#qed

*Excluding two successful outcomes.* The worker's full postcondition carries more information than the safety theorem reports. Suppose we hold the outcomes of two worker calls sharing the same receipt name. Even if their callback contracts promise different result assertions, we can derive

$ &always(gamma saved (d mapsto v)) sep outcome(Phi,x,r) sep outcome(Psi,x,s) \
   &quad tack.r pure(r=unit or s=unit). $

Each successful outcome includes a grant. If both calls succeeded, the two grants would supply two resources. Agreement with the displayed receipt would tell us that both satisfy $d mapsto v$. Holding two full shares of $d$ at once contradicts validity.

The premise requires us to own both outcomes at once. In the safety proof for @fig-race, we deliberately discard the child's outcome to match the fork postcondition $emp$. The safety theorem therefore guarantees that all threads are safe, while saying nothing about the child's result. Counting successful claims across an execution history would require a way to observe both threads.

*Bounded executions.* The executable tests in @noel can inspect both outcomes and the trace of each run. Starting from the empty heap and choosing fresh addresses in order, they explore every scheduling choice up to a step bound. For the slot race it uses inputs $n in \{0,1,2,4\}$, initial data $42$, and bounds of $32+2n$ steps. All 19,751 schedules in this search finished within their bounds, with the parent winning 3,511 times and the child 16,240 times. Those counts describe branches of a finite search tree and carry no probability distribution.

The tests check that the winner alone reads the private cell. Two deliberate errors illustrate what the traces can reveal. A faulty worker that reads the slot without clearing it admits a schedule with two successes, and omitting the job entry from the code table causes the winning call to get stuck.

== The worker proof in Lean <mechanization>

The Lean proof in @fig-lean makes the division of resources at the comparison explicit. Its statement is the worker rule of @fig-worker, parameterized by a slot implementation `b` and a key `k`.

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

Here `b.names k` is the receipt predicate for key `k`, and `Φ x` fixes the callback input. Passing `using [Hs]` sends only the shared slot assertion into the comparison, leaving the offer untouched in the proof context until the successful branch needs it. The proof relies solely on the slot's public operation and the agreement of receipts. The formula stored inside the invariant stays private to the implementation.

The typeclass parameter `[LogicFor w]` supplies the hypotheses of @hypotheses for a fixed world `w`. Because the same parameter governs both the callback specification inside `offer` and the `WP` in the conclusion, one theorem serves both closed proofs and the mutual recursion of @reentry. A library that is also polymorphic in the language and model can instead abstract over `[c : Local.Logic]`.

When adequacy calls for a closed judgment, #box[`closed w =>`] selects it explicitly. No default instance silently specializes a library theorem to the closed case. If several environments are in scope, the author resolves any ambiguity with a local instance, aided by diagnostics and the pretty printer to confirm which argument was chosen. At the kernel level, the theorem itself has ordinary Lean parameters.

The program tactics used here come from Carol, which builds on Jingle @jingle. Its design follows the separation between entailments and proof contexts in the Iris Proof Mode @ipm and MoSeL @mosel, and its implementation draws on Iris in Lean @irislean. The resource model, the fixed points, and the proof of closure can all be checked independently of the interactive tactics.

The Lean development @noel checks the library and its examples, replays declarations through the kernel, and audits their transitive axiom dependencies for admitted proofs. Such an audit tells us which axioms a theorem rests on. To learn what a theorem assumes about a model or a code table, we still have to read its statement.

== Linking the slot with a lock and a recursive reference <linked>

A proof of a closure's contract assumes that a particular code-table lookup selects the body we verified. Linking discharges those assumptions across an entire program. We now combine four libraries under one code table, keeping labels $3$ and $4$ for the slot while assigning labels $0$, $1$, and $2$ to a recursive copier, a procedure called through a reference, and spin-lock acquisition, respectively. The same two resource banks used for the race suffice for the whole program.

*The critical section.* The program begins by allocating a spin lock and a data cell. Two threads compete under the lock to read the cell, copy its contents, and write the copy back. Writing $P$ for ownership of this cell and $e$ for the critical section, the lock protects

$ P sep always triple(P,e,P). $

A formula describes the cell in the first conjunct. The persistent conversion of @fig-storage supplies the contract in the second. Acquiring the lock hands the thread both the cell and the contract. Running $e$ returns the cell, and the contract remains available to restore the protected assertion on release. The contract itself is proved using the HeapLang version of the traversal from @traversal with the recursive copier as its callback, so the traversal library needs to know nothing about locks. Indeed, the traversal in @traversal also has a separate implementation in a language of finite trees with no heap at all.

*Landin's knot.* Next, the parent allocates a reference cell and stores in it a closure that captures that very reference. On input zero, the closure returns zero. On input $n+1$, it reads the reference and invokes the stored closure on $next(n)$, where $next : NN -> NN$ is an arbitrary function. An invariant identifies the closure returned by the read, and the pending contract justifies the recursive call.

The specification promises only that any returned value is zero. Choosing $next(n) = n+1$ shows why induction on the input would be too restrictive. The call can repeat the same positive input forever and still satisfy this specification.

*The final race.* Whenever the knot returns, its result initializes the private cell of @fig-race. As soon as its own worker returns, the parent copies that result with the procedure used inside the critical section, even if the race's child is still running or has not yet started. There is no join in either phase. The child forked for the lock may also still be running while the parent allocates the reference or launches the race.

#theorem[Safety of the linked program][
  For every finite initial heap, initial datum, function $next$, natural input to the knot and job argument $x$, all threads are safe. If the main thread returns, it returns $unit$ or $[x]$.
]

#proof
The lock program, the knot, and the race each satisfy a specification with precondition $emp$. Sequencing them with #rule-name[wp-bind] of @fig-wp-rules yields the result disjunction of @race. Since the copier returns its argument unchanged, that disjunction carries over to the final return value. The fork rules applied in the lock and slot proofs have already discharged the proof obligations for both child threads, so @adequacy gives safety of the whole pool.
#qed
