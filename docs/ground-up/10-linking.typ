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

#formal[HeapLang primitive rules. In #smallcaps[twp-cas], $v'=u$ if $v=w$, and $v'=v$ otherwise. The comparison returns the value read.][
  #named-rules(
    ("twp-alloc", $emp tack.r twp_msk alloc(v) post(a. med a mapsto v)$),
    ("twp-load", $ell mapsto_q v tack.r twp_msk load(ell) post(r. med pure(r=v) sep ell mapsto_q v)$),
    ("twp-store", $ell mapsto v tack.r twp_msk write(ell,u) post(r. med pure(r=unit) sep ell mapsto u)$),
    ("twp-free", $ell mapsto v tack.r twp_msk free(ell) post(r. med pure(r=unit))$),
    ("twp-cas", $ell mapsto v tack.r twp_msk CAS(ell,w,u) post(r. med pure(r=v) sep ell mapsto v')$),
    ("twp-cas-fail", $v != w$, $ell mapsto_q v tack.r twp_msk CAS(ell,w,u) post(r. med pure(r=v) sep ell mapsto_q v)$),
  )
] <fig-heap>

Interpret $S(h)$ by the heap authority and set $forkpost(v)=emp$. A points-to with a non-address as its left operand is false. Apply the lifting rule of @rules to obtain @fig-heap. Compare the two rules for compare-and-swap. When failure is known in advance the instruction needs the same permission as a load. A possible write requires a full share.

For allocation use infinitude of locations for progress and the freshness update for the particular location chosen by *each* step. For a load the guard is the binding in the current heap. The share and the authority establish it together. At the slot, either branch of the invariant gives the full share needed for #smallcaps[twp-cas].

== The two-worker race <race>

The producer of @slot can now be written in this language. In @fig-race the two labels refer to the bodies in @fig-jobs. Both closures capture the same pair of addresses.
#program(```text
race(x, v) =
    a := alloc(unit)
    d := alloc(v)
    store(a, closure(3, [a,d]))
    fork(call(closure(4, [a,d]), x))
    return call(closure(4, [a,d]), x)
```, [The main thread and its child compete for the same job.]) <fig-race>

#theorem[Safety of the race][
  For every finite initial heap $h$ and all values $x,v$, all threads of $race(x,v)$ are safe. Whenever the main thread returns $r$, either $r=unit$ or $r=[x]$.
]
#proof Choose the sum of a heap bank and an agreement bank for saved assertions. The two allocations give full ownership of different addresses. Put $P=d mapsto v$ and let $f$ be the closure stored at $a$. The store returns $a mapsto f$. The cell assertion has an exact code, so @receipts supplies a fresh $gamma saved P$. Give the occupied branch of @naming to the invariant allocation rule. The receipt also gives the exactness evidence needed to represent the private input inside this branch. The producer retains
$ H = always shared sep always (gamma saved P). $

We need the same worker specification in two places. To obtain it once and for all, use the group of @reentry. For the job, reading $d$ returns $P$ and the nested worker uses only a copy of $H$. For the worker, opening around the compare-and-swap yields either failure or a grant. Restore the empty branch before using that grant. Agreement identifies the grant's input with the one required by the pending job specification. Calling the job then returns $x$ and the grant. Both call instructions take a step to the bodies in the chosen code table, so @groups closes these specifications together.

Duplicate $H$ for the parent and child. Weaken the child's postcondition to $emp$ and apply the fork rule. Apply the worker rule again in the parent. Its outcome entails the claimed pure disjunction by forgetting the returned grant. Initialization in @atomic-access supplies the empty table and authority for $h$. Pool safety in @adequacy gives the result. #qed

*Why only one winner?* Apply the outcome predicate of @fig-worker to two results for the same name. The providers may even promise different results.
$ &always(gamma saved (d mapsto v)) sep outcome(Phi,x,r) sep outcome(Psi,x,s) \
   &quad tack.r pure(r=unit or s=unit). $
If both results are successes, each contains a grant. Using agreement twice gives two full permissions for $d$, contradicting validity. This argument can combine *two owned outcomes*. The preceding program discards the child's outcome. Its physical safety theorem therefore reports only the main return value. A trace theorem counting successful events would need an observation of both threads.
