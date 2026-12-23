#import "layout.typ": *
#import "symbols.typ": *

= A reentrant worker in HeapLang <linking>
#let alloc = instr("alloc")
#let free = instr("free")
#let write = instr("store")
#let race = instr("race")
#let next = math.upright("next")
#let forkpost = $Phi_"f"$

We can now finish the worker proof. The producer has to install a slot that hides the job's precondition and supply a contract for a job that calls the worker back. We will verify a program that does both, allocating the slot and the private cell at run time.

== From fractional ownership to heap instructions <heap>

The proof of the worker uses two facts about a cell. A read preserves the permission to read again, and a thread that owns the entire cell can change its contents. Following the division between the generic heap library in Iris @genheap and the interpretation of physical state @iris[§7.3], we first derive these facts for a resource algebra of finite maps. We then connect the algebra to the steps of HeapLang.

*The heap resource.* For location and value types $L$ and $V$, a resource contains an optional exclusive authority over a finite map $h : L fmap V$ and a nonnegative rational share $s(ell,v)$ for each location and value. Multiplication combines the authorities and adds the shares pointwise. Two authorities conflict, and every core is the unit. For validity there must be a finite map $h$ that agrees with the authority, if present, and satisfies
$ forall ell,v. quad s(ell,v) <= 1 quad "and" quad
  (s(ell,v)>0 ==> h(ell)=v). $
Even in the absence of an authority, a single finite witness must account for every positive share. Thus only finitely many locations can have positive shares, and all positive shares at one location must agree on its value.

Write $ell mapsto_q v$ for ownership of a fragment with share $q$ at $(ell,v)$ in a designated bank, omitting the subscript for $q=1$. A nonpositive $q$ denotes an invalid fragment. For $p,q>0$ we obtain the usual laws of fractional permissions @frac @bornat.
$ ell mapsto_(p+q) v both (ell mapsto_p v) sep (ell mapsto_q v), \
  (ell mapsto_p v) sep (ell mapsto_q u) tack.r pure(v=u and p+q <= 1). $

Any positive valid share suffices to identify a binding in the authoritative heap. To change or remove the binding, consider a frame compatible with the authority and a full share at $(ell,v)$. Agreement excludes a share at any other value, and the upper bound on the sum excludes any further positive share at $v$. The frame therefore imposes no constraint at $ell$. For allocation the absence of $ell$ from the authoritative map already excludes all positive shares there. These are frame-preserving changes to a resource. A second instance of the very same algebra can record the workers' contributions to the counter in @clients.

#formal(<fig-heap>)[HeapLang primitive rules. In #rule-name[twp-cas], $v'=u$ if $v=w$, and $v'=v$ otherwise. The comparison returns the value read.][
  #named-rules(
    ("twp-alloc", $emp tack.r twp_msk alloc(v) post(a. med a mapsto v)$),
    ("twp-load", $ell mapsto_q v tack.r twp_msk load(ell) post(r. med pure(r=v) sep ell mapsto_q v)$),
    ("twp-store", $ell mapsto v tack.r twp_msk write(ell,u) post(r. med pure(r=unit) sep ell mapsto u)$),
    ("twp-free", $ell mapsto v tack.r twp_msk free(ell) post(r. med pure(r=unit))$),
    ("twp-cas", $ell mapsto v tack.r twp_msk CAS(ell,w,u) post(r. med pure(r=v) sep ell mapsto v')$),
    ("twp-cas-fail", $v != w$, $ell mapsto_q v tack.r twp_msk CAS(ell,w,u) post(r. med pure(r=v) sep ell mapsto_q v)$),
  )
]

*The machine.* HeapLang uses natural numbers as locations. Its values include $unit$, numbers, locations, closures and finite trees of values. A closure pairs a numeric label with a captured value. Given a label, a capture and an argument, a code table may supply a body. Successful lookup takes one physical step to the body, whereas a call with a missing entry gets stuck. Sequencing passes the value of one expression to its continuation. The remaining instructions allocate, load, store, free, compare and swap, or fork a thread. Allocation may choose any absent location. A comparison tests structural equality and returns the old value.

The state interpretation $S(h)$ owns the heap authority and the child postcondition is $forkpost(v)=emp$. A points-to assertion whose left operand is not an address is false. With these choices the lifting rule of @rules gives the primitive laws in @fig-heap. For a load, a positive share and the authority establish that the physical heap contains the required binding. For allocation, infinitely many possible addresses guarantee progress in every finite heap. The freshness update applies to whichever address the machine selects.

The two rules for compare-and-swap illustrate the distinction between reading and writing. If the comparison is known to fail, the instruction needs only the permission required by a load. When it might succeed, the caller needs a full share. Both branches of the slot invariant provide that share.

== Mutual recursion between a worker and its job <reentry>

The job closure $f$ captures the slot address $a$ and the private address $d$. By capturing the same pair, the worker can reconstruct the closure to look for in the slot. The job in @fig-jobs calls itself on the predecessor of a positive natural number. On every other input, including zero, it reads the private cell and calls the worker again. In either case it promises to return its argument unchanged.

#formal(<fig-jobs>)[The two mutually recursive closures and their proposed contracts.][
  #listing(```text
worker(x) = tryRun(a, job, x)
job(n+1)  = 1 + job(n)
job(x)    = load(d) ; worker(x) ; return x
```)
  $ H eqdef always shared sep always(gamma saved P) quad quad Phi(x,y) eqdef pure(y=x) $
  $ &triple(H, worker(x),r. med outcome(Phi,x,r)) \
    &triple(H sep P, job(x),y. med pure(y=x) sep P) $
]

Put $P=d mapsto v$. The assertion $H$ in @fig-jobs consists of a persistent handle to the shared slot and a persistent receipt naming $P$. Both procedures can use $H$ as often as they wish. Only the job requires actual ownership of $d$ at entry. We verify the bodies under the two proposed specifications, taking the index of @groups to range over the disjoint union of worker inputs and job inputs.

*The worker body.* The worker must supply the offer from @fig-worker. It chooses $P$ as the hidden assertion and supplies a copy of the receipt in $H$. For the boxed callback contract it can use the pending job specification. That specification requires $H sep P$, whereas the offer asks the caller to provide only $P$. This is exactly where persistence matters. The worker can keep a copy of $H$ inside the proof of the boxed contract.

We can now apply the worker rule. It uses the same argument about the comparison as in @slot. On failure the worker returns $unit$. On success it restores the empty branch of the invariant and keeps a grant, a receipt together with the resource it names. Agreement identifies that resource with $P$. The pending job contract justifies the call, and its postcondition lets the worker package the grant again alongside the returned value.

*The job body.* At a positive input we use the sequencing argument of @closure. The recursive call returns the predecessor together with $P$, and incrementing the result restores the original input. In the other branch the load preserves $P$. The nested worker requires only $H$, so we can frame $P$ around the entire call, discard its result and return $x$. In an execution of this program the nested worker will find the slot empty. The proof works without having to predict what that worker sees.

The code table assigns label $3$ to the job and $4$ to the worker. With the captured pair $[a,d]$ each call steps to the body we have just checked. These two lookups discharge the operational premises of @groups and give closed specifications for both procedures. The receipt tells the worker which resource it has acquired. The call steps justify the assumptions under which it uses that resource.

== Safety of the two-worker race <race>

The producer can now start two workers. In @fig-race it allocates the slot and the private cell before constructing either closure, so both closures can capture the same pair of fresh addresses. The table entries are those of @reentry.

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
#proof Use a heap bank and an agreement bank for saved propositions. The two allocations give full ownership of distinct addresses. After storing the job closure $f$ at $a$, the producer owns $a mapsto f$ and $P=d mapsto v$. Since the cell assertion has an exact representation, the producer can allocate a fresh receipt $gamma saved P$ by @receipts.

To install the slot, the producer must justify both the initial contents of the invariant and the representation of its body. The occupied branch is precisely
$ a mapsto f sep (gamma saved P) sep P. $
The receipt carries evidence that $P$ has an exact representation, so the producer can also justify storing the hidden precondition in this branch. After allocating the invariant it retains $H=always shared sep always(gamma saved P)$. Both workers can start with this assertion even though neither yet owns the private cell.

Give a copy of $H$ to the child. Its worker specification from @reentry can be weakened to the child postcondition $emp$, so the fork rule applies. Using the other copy in the parent gives $outcome(Phi,x,r)$. On success the returned value $y$ satisfies $y=x$, and we can forget the accompanying grant. On failure $r=unit$. Initialization as in @atomic-access supplies the empty invariant table and the heap authority for $h$, so the pool adequacy theorem of @adequacy yields the result. #qed

*Excluding two successful outcomes.* The worker's full postcondition supports another conclusion. Suppose we hold the outcomes of two calls for the same receipt name. Even if the contracts promise different result assertions, we have
$ &always(gamma saved (d mapsto v)) sep outcome(Phi,x,r) sep outcome(Psi,x,s) \
   &quad tack.r pure(r=unit or s=unit). $
A success includes a grant. If both calls succeeded, agreement with the displayed receipt would give us two full shares of $d$, contradicting validity.

This argument requires ownership of both outcomes. In the proof of the race we deliberately discard the child's outcome to meet the fork postcondition. The safety theorem consequently reports only the main thread's result. Counting successful claims in an execution history would require a way to observe both threads.

== Linking the slot with a lock and a recursive reference <linked>

A library proof about a closure assumes that a particular lookup selects the body it has verified. Linking discharges these assumptions. We use one code table for four libraries, retaining labels $3$ and $4$ for the slot. Labels $0$, $1$ and $2$ select a recursive copier, a procedure called through a reference and spin-lock acquisition, respectively. The two resource banks used for the race suffice for the entire program.

*The critical section.* The program first allocates a lock and a data cell. Two threads compete to read the cell, copy its contents and write them back under the lock. Let $P$ denote ownership of this cell and $e$ the critical section. The lock protects
$ P sep always triple(P,e,P). $
A formula describes the cell in the first conjunct. For the second we retain the proof of the contract in a persistent conversion, as in @fig-storage. On acquisition the thread receives both the cell and the contract. Executing $e$ returns the cell, and the contract remains available to restore the protected assertion on release. The proof of the contract uses the HeapLang version of the traversal from @traversal with the recursive copier as callback. The traversal library needs to know nothing about locks.

*Landin's knot.* The parent next allocates a reference and fills it with a closure that captures the reference itself. On input zero the closure returns zero. On input $n+1$ it reads the reference and calls its contents on $next(n)$, where $next : NN -> NN$ is arbitrary. An invariant identifies the closure obtained by the read, and the pending contract justifies the recursive call.

The specification promises that any result is zero. Taking $next(n)=n+1$ shows why induction on the input would be too restrictive. The call can repeat the same positive input forever and still meet this specification.

*The final race.* If the knot returns, its result initializes the private cell in @fig-race. After the race the parent copies its result with the procedure it used under the lock. There is no join between phases. The lock's child may still be running while the parent allocates the reference or starts the race.

#theorem[Safety of the linked program][
  For every finite initial heap, initial datum, function $next$, natural input to the knot and job argument $x$, all threads are safe. If the main thread returns, it returns $unit$ or $[x]$.
]
#proof The lock program, the knot and the race each have a specification with precondition $emp$. Sequencing them by #rule-name[wp-bind] of @fig-wp-rules gives the result disjunction of @race. The copier returns its argument unchanged, so the disjunction also holds for the final result. The fork rules used in the lock and slot proofs have already established the obligations for both children. We conclude by @adequacy. #qed

The counter and stack clients in @clients use a table that supplies labels $5$ through $7$ and delegates the remaining labels to a parameter. The stack requires only the heap bank. The counter uses a second finite map indexed by the two worker identities. Both proofs work from arbitrary finite heaps. At the other extreme, the traversal in @traversal has a separate implementation in a language of finite trees with no heap at all.

*Bounded executions.* The executable tests @noel explore every scheduler choice up to a bound, starting from the empty heap and choosing fresh addresses in order. For the slot they use inputs $n in \{0,1,2,4\}$, initial data $42$ and bounds of $32+2n$ steps. All 19,751 schedules in this search completed within their bounds. The parent won 3,511 times and the child 16,240 times. These counts describe the branches of a search tree. They carry no probability distribution.

Unlike the safety theorem, the tests inspect both outcomes and the trace of each run. They check that the winner alone reads the private cell. A deliberately faulty worker that reads the slot without clearing it admits a schedule with two successes. Omitting the job entry from the code table causes the winning call to get stuck.

== The worker proof in Lean <mechanization>

In @fig-lean we can see how the proof divides the resources at the comparison. Its statement is the worker rule of @fig-worker, parameterized by a slot implementation `b` and a key `k`.

#program(<fig-lean>, ```lean
theorem tryRun_spec [LogicFor w] (Φ : Val → Val → A)
    (k : b.Key) (a f x : Val) :
    b.shared k a f ∗ offer (b.names k) f Φ ⊢
      WP (tryRun a f x) { r => outcome b k (Φ x) r } := by
  unfold tryRun
  iintro ⟨Hs,Hoffer⟩
  wp_apply (b.take k a f) using [Hs] as seen H
  by_cases h : seen = f
```, [The worker rule in Lean, with the proof up to the case split on the comparison.])

The expression `b.names k` denotes the receipt predicate at this key, and `Φ x` fixes the callback input. The proof passes the shared assertion to the comparison with `using [Hs]`. This leaves the offer in the proof context until the successful branch needs it. The proof uses only the public operation of the slot and agreement of receipts. The formula stored in the invariant is private to the implementation.

The parameter `[LogicFor w]` supplies the hypotheses of @hypotheses for a fixed world. It is shared by the callback specification inside `offer` and the `WP` in the conclusion. This is what allows the same theorem to be used in a closed proof and in the mutual recursion of @reentry. A library polymorphic in the language and model as well can use `[c : Local.Logic]`.

At the point where adequacy requires a closed judgment, #box[`closed w =>`] selects it explicitly. There is no default instance that silently specializes a library theorem to this case. When several environments are available, the author can resolve an ambiguous use with a local instance. Diagnostics and the pretty printer help identify the selected argument. The theorem itself has ordinary Lean parameters.

Carol, which provides the program tactics used here, builds on Jingle @jingle. The design follows the distinction between entailments and proof contexts in the Iris Proof Mode @ipm and MoSeL @mosel, and the implementation draws on Iris in Lean @irislean. The resource model, fixed points and proof of closure can all be checked independently of the interactive tactics.

The Lean development @noel checks the library and its examples, replays declarations with the kernel and audits their transitive axiom dependencies for admitted proofs. An audit can tell us which axioms a theorem depends on. To see what the theorem assumes about a model or a code table, we must still read its statement.
