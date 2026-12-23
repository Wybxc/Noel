#import "layout.typ": *
#import "symbols.typ": *

= Putting the pieces together <linking>
#let alloc = instr("alloc")
#let free = instr("free")
#let write = instr("store")
#let race = instr("race")
#let next = math.upright("next")
#let forkpost = $Phi_"f"$

== A language-independent heap and HeapLang <heap>

The traversal example has an implementation in a language of finite trees with no heap at all. The slot needs rather more. We give it a heap by first constructing a library of ghost resources, following the separation between the generic heap library in Iris @genheap and the interpretation of physical state @iris[§7.3].

Let $h : L fmap V$ be a finite heap. The resource contains an exclusive optional authority for a whole heap and a nonnegative rational share $s(ell,v)$ at each location and value. Multiplication merges the authorities and adds shares pointwise. A witness for validity is a finite heap $h$ agreeing with the authority if present and satisfying
$ forall ell,v. quad s(ell,v) <= 1 quad "and" quad
  (s(ell,v)>0 ==> h(ell)=v). $
Two authorities conflict. All cores are the unit. Even without an authority, the witness bounds the locations with positive shares and ensures agreement on values.

Write $ell mapsto_q v$ for the single share $q$ at $(ell,v)$ in a designated bank. A nonpositive share denotes an invalid fragment. Omit the subscript for $q=1$. The fractional permission discipline @frac @bornat follows directly. For $p,q>0$,
$ ell mapsto_(p+q) v both (ell mapsto_p v) sep (ell mapsto_q v), \
  (ell mapsto_p v) sep (ell mapsto_q u) tack.r pure(v=u and p+q <= 1). $
A read can use any positive valid share. Writing or freeing uses a full share. To see why the update is possible, fix a frame compatible with the authority and the full share. Agreement excludes a different value in the frame and the upper bound excludes any further positive share at the same value. Thus the frame cannot observe a change at that location. For allocation, absence from the authoritative heap already excludes every positive share there. These proofs involve no syntax of programs. A second bank of the same algebra can serve as a purely logical record of contributions.

*The machine.* HeapLang uses natural-number locations and values built from unit, numbers, locations, closures and finite trees of values. A closure pairs a numeric label with a captured value. A code table takes the label, capture and argument to an optional body. Successful lookup takes a physical step to the body. A missing entry can get stuck. Sequencing binds a value in its continuation. The remaining instructions allocate, load, store, free, compare-and-swap and fork. The comparison uses structural equality and returns the old value. Allocation may choose *any* absent location.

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

Interpret $S(h)$ by the heap authority and set $forkpost(v)=emp$. A points-to with a non-address as its left operand is false. Apply the lifting rule of @rules to obtain @fig-heap. Compare the two rules for compare-and-swap. When failure is known in advance the instruction needs the same permission as a load. A possible write requires a full share.

For allocation use infinitude of locations for progress and the freshness update for the particular location chosen by *each* step. For a load the guard is the binding in the current heap. The share and the authority establish it together. At the slot, either branch of the invariant gives the full share needed for #rule-name[twp-cas].

== The two-worker race <race>

The producer of @slot can now be written in this language. In @fig-race the two labels refer to the bodies in @fig-jobs. Both closures capture the same pair of addresses.

#theorem[Safety of the race][
  For every finite initial heap $h$ and all values $x,v$, all threads of $race(x,v)$ are safe. Whenever the main thread returns $r$, either $r=unit$ or $r=[x]$.
]
#proof Choose the sum of a heap bank and an agreement bank for saved assertions. The two allocations give full ownership of different addresses. Put $P=d mapsto v$ and let $f$ be the closure stored at $a$. The store returns $a mapsto f$. The cell assertion has an exact code, so @receipts supplies a fresh $gamma saved P$. Give the occupied branch of @naming to the invariant allocation rule. The receipt also gives the exactness evidence needed to represent the private input inside this branch. The producer retains
$ H = always shared sep always (gamma saved P). $

#program(<fig-race>, ```text
race(x, v) =
    a := alloc(unit)
    d := alloc(v)
    store(a, closure(3, [a,d]))
    fork(call(closure(4, [a,d]), x))
    return call(closure(4, [a,d]), x)
```, [The main thread and its child compete for the same job.])

We need the same worker specification in two places. To obtain it once and for all, use the group of @reentry. For the job, reading $d$ returns $P$ and the nested worker uses only a copy of $H$. For the worker, opening around the compare-and-swap yields either failure or a grant. Restore the empty branch before using that grant. Agreement identifies the grant's input with the one required by the pending job specification. Calling the job then returns $x$ and the grant. Both call instructions take a step to the bodies in the chosen code table, so @groups closes these specifications together.

Duplicate $H$ for the parent and child. Weaken the child's postcondition to $emp$ and apply the fork rule. Apply the worker rule again in the parent. Its outcome entails the claimed pure disjunction by forgetting the returned grant. Initialization in @atomic-access supplies the empty table and authority for $h$. Pool safety in @adequacy gives the result. #qed

*Why only one winner?* Apply the outcome predicate of @fig-worker to two results for the same name. The providers may even promise different results.
$ &always(gamma saved (d mapsto v)) sep outcome(Phi,x,r) sep outcome(Psi,x,s) \
   &quad tack.r pure(r=unit or s=unit). $
If both results are successes, each contains a grant. Using agreement twice gives two full permissions for $d$, contradicting validity. This argument can combine *two owned outcomes*. The preceding program discards the child's outcome. Its physical safety theorem therefore reports only the main return value. A trace theorem counting successful events would need an observation of both threads.

== Linking the libraries <linked>

A proof about a closure call has an operational premise. Its label must select the body for which the proof was checked. The recursive entry rule of @groups uses this lookup as its first step. We now discharge the lookup premises for four libraries with a single code table. Labels $0$, $1$ and $2$ select the recursive copier, a procedure invoked through a reference and spin-lock acquisition. Labels $3$ and $4$ select the job and the worker of @fig-jobs. Each of the last two takes a pair of addresses as its environment. The resource layout still consists of the two banks used in @race.

*The lock.* Allocate a lock and a data cell. Two threads compete to read, copy and write back the contents of the data cell under the lock. Let $P$ own the cell and let $e$ be the critical section. The protected assertion is
$ P sep always triple(P,e,P). $
The code for $P$ describes the cell. The conversion for the second conjunct retains the proof of the contract, as in @fig-storage. On acquisition a thread gets the cell and the reusable contract. Invocation spends the cell and returns it. The contract survives, so release can restore the whole payload. To prove that contract we instantiate the traversal of @traversal with the recursive copier. The traversal proof is independent of the lock.

*The knot.* The parent next allocates a reference and fills it with a closure that captures that very reference. On input zero the closure returns zero. On input $n+1$ it reads the reference and calls its contents on $next(n)$. This is Landin's knot. The specification promises that any returned result is zero. The proof allows an arbitrary function $next : NN -> NN$. In particular $next(n)=n+1$ can repeat a positive input forever. A proof by induction on the numerical input would miss this case.

*The race.* If the knot returns, its result initializes the private cell of @fig-race. The parent runs the race and copies its result with the same procedure it used under the lock. No join separates the phases. The lock's child can still be executing while the parent allocates the reference or the new slot.

#theorem[Linked program][
  From any finite initial heap, for any initial datum, function $next$, natural input to the knot and argument $x$ to the job, all threads are safe. If the main thread returns, it returns $unit$ or $[x]$.
]
#proof Each of the first three specifications accepts $emp$. Sequence them using #rule-name[wp-bind] of @fig-wp-rules. The third gives the result disjunction in @race. The last call returns its argument unchanged, so this disjunction holds for the main result. In this reasoning the fork rule has already transferred the obligations of both children to their own threads. Apply safety of the pool from @adequacy. #qed

The counter and stack of @clients are separate clients. Their table overrides labels $5$ through $7$ and delegates the remaining labels to a parameter. The stack needs only the heap. The counter adds a second finite map, indexed by two worker identities, for contributions. Neither proof assumes that an unrelated heap address is initially free. The traversal proof in the language of finite trees also stands on its own. It does not require an instance of the heap library.

*Finite executions.* The executable tests in @noel explore all scheduler choices up to a bound, starting in the empty heap and choosing fresh addresses in order. For the job slot they take inputs $n in \{0,1,2,4\}$, initial data $42$ and bounds $32+2n$. All 19,751 schedules completed within these bounds. The parent won 3,511 times and the child 16,240 times. These counts describe a search tree, with no probability distribution on its branches. A deliberately broken worker that reads the slot and leaves it occupied admits a schedule with two successes. Removing the job entry makes the winning call get stuck. These observations complement the two general arguments in @race.

== Mechanization <mechanization>

#program(<fig-lean>, ```lean
theorem tryRun_spec [LogicFor w] (Φ : Val → Val → A)
    (k : b.Key) (a f x : Val) :
    b.shared k a f ∗ offer (b.names k) f Φ ⊢
      WP (tryRun a f x) { r => outcome b k (Φ x) r } := by
  unfold tryRun
  iintro ⟨Hs,Hoffer⟩
  wp_apply (b.take k a f) using [Hs] as seen H
  by_cases h : seen = f
```, [The statement of the worker rule in Lean and the beginning of its proof, through the case split.])

Compare @fig-worker with @fig-lean. The theorem takes a slot implementation `b` and a key `k`. The term `b.names k` is the receipt predicate at this key. The argument `Φ x` fixes the callback input. The theorem uses only the slot's public operation and agreement. In particular, the worker never needs to see the code stored in the invariant. In the proof, `using [Hs]` gives the operation exactly the shared assertion. The offer stays in the context until the successful branch needs to call the job.

The parameter `[LogicFor w]` supplies the hypothesis environment of @hypotheses for a fixed world. A theorem quantified over that parameter applies in either a closed or a recursive proof. A library that also abstracts over the language and the model can quantify over `[c : Local.Logic]`. At the boundary with adequacy, #box[`closed w =>`] selects the completed judgment. There is no default instance silently making that choice. When several environments are in scope an explicit local instance can resolve an ambiguous use. Diagnostics and pretty-printing help the author see which argument was selected. The resulting theorem has ordinary Lean parameters.

Carol is the program-facing part of the proof mode. It builds on Jingle @jingle, following the separation between mathematical entailments and proof contexts in the Iris Proof Mode @ipm and MoSeL @mosel. The implementation draws on Iris in Lean @irislean. The resource model, fixed points and closure proof can be checked independently of the interactive tactics. The development @noel checks the library and its examples in Lean, replays declarations with the kernel and audits their transitive axiom dependencies. The audit checks for admitted proofs. It leaves all premises visible in the statements, including the assumed laws of abstract models and the code-table conditions at library boundaries.
