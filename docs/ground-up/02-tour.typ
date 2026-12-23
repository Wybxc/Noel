#import "layout.typ": *
#import "symbols.typ": *

= A tour of Noel <tour>
#let run = instr("tryRun")
#let xs = $arrow(x)$
#let callback = logic("Callback")

== A shared one-shot slot <slot>

A producer fills cell $a$ with a closure $f$, where $f != unit$, and gives two workers the pair $(a,f)$. Each runs the code in @fig-slot with its own argument $x$. The machine returns the *old value* from a compare-and-swap.
#program(```text
tryRun(a, f, x) =
    seen := CAS(a, f, unit)
    if seen = f then
        y := seen(x)
        return [y]
    else return unit
```, [Claiming a job from the shared slot.]) <fig-slot>
The singleton $[y]$ is a tagged result. In particular, $[unit]$ records a successful invocation of a job that returned $unit$. A bare $unit$ reports that the worker failed to acquire the job. Neither the address nor the closure value is secret.

Suppose the job needs full ownership of another cell $d$ containing $v$. Write $P$ for $d mapsto v$. The producer installs a shared invariant with body
$ I eqdef (a mapsto f sep P) or a mapsto unit. $
Everyone may hold a copy of $inv(I,ns)$. If the handle could be freely exchanged for $I$, two workers could each obtain a full cell at $a$, which is impossible. Instead let $msk$ be the set of invariant names available to a worker and put $msf=rest$. When $ns^arrow.t subset.eq msk$ the access rule gives
$ inv(I,ns) tack.r fupd(msk,msf) (I sep (I wand fupd(msf,msk) emp)). $

Read the outside arrow as permission to change the mask and obtain what follows. On the right we have both the contents and an obligation to put them back. The smaller mask prevents this thread from taking the contents again. The rule for a physically atomic instruction lets us use the opening around the compare-and-swap, provided we restore the mask in its postcondition.

#block(above: 0.85em, below: 0.85em, breakable: false)[
  #set text(size: 9.8pt)
  #table(columns: (1.4fr,1fr,1.15fr,1fr), align: horizon, inset: 5pt,
    stroke: (x,y) => (top: if y <= 1 {0.4pt}, bottom: if y == 2 {0.4pt}),
    [*Before the step*], [*Seen*], [*Put back*], [*Keep*],
    [$a mapsto f sep P$], [$f$], [$a mapsto unit$], [$P$],
    [$a mapsto unit$], [$unit$], [$a mapsto unit$], [$emp$])
]

The winner can now spend $P$ on the call. The loser has no call to justify. Closing took the right disjunct in *both* rows. In the first row this change of disjunct is exactly what released the resource. By the time control enters user code the slot is empty and the invariant is already closed.

== From a job to an unknown callback <callback>

The question also arises for embedded code pointers. In XCAP @xcap the logic must describe the behavior of code reached indirectly through data. Here the code is a closure supplied to a library. One client might install a job reading a single cell, another a job that requires an entire data structure. Can the library invoke either one without inspecting the representation? For an input assertion $P$ and a result relation $Phi$, a provider offers
$ always forall x. med triple(P, f(x), y. med Phi(x,y) sep P). $

Three things are present at the call site. The value $f$ names executable code. The boxed assertion supplies a reusable rule about the code. The winning worker supplies a single instance of $P$. In Noel an unboxed triple abbreviates $P wand wp e post(Phi)$, so eliminating the box, specializing at $x$ and applying the wand gives
$ (always forall z. med triple(P,f(z),y. med Phi(z,y) sep P)) sep P
   tack.r wp f(x) post(y. med Phi(x,y) sep P). $
After the call $P$ is available because the postcondition returned it. The box on its own could never have furnished it. The original Iris triple @iris[Fig. 14] includes this box in its definition. In Noel the client writes it explicitly. In particular two clients may share the boxed rule even if only one of them owns the input.

== Hiding and naming the input <naming>

There is a gap in this argument if the proof of the shared slot hides its input behind $exists P$ and the supplier of the rule independently hides its input behind $exists Q$. These binders need not choose the same witness. Even two proofs about the same physical closure can describe different preconditions.

To match the witnesses the producer allocates a name $gamma$ and obtains a receipt $gamma saved P$. Saved propositions in iCAP track how their names are shared using fractions @saved. We follow Iris 2.0 @iris2[§4.3] in writing a double arrow and giving the client a persistent receipt. The most useful rule for it is
$ (gamma saved P) sep (gamma saved Q) tack.r pure(P=Q). $
This is an equality of assertions. It does not reveal whether either one holds. For instance, a receipt naming $fls$ would be harmless. A rule extracting its contents would be disastrous.

#formal[The worker's specification. The slot $a$, the closure $f$ and the receipt name $gamma$ are fixed.][
  *Shared state and callback*
  $ shared eqdef pure(f != unit) sep exists P. med inv((a mapsto f sep (gamma saved P) sep P) or a mapsto unit,ns) $
  $ offer(Phi) eqdef &exists P. med always (gamma saved P) sep \
      &always forall x. med triple(P,f(x),y. med Phi(x,y) sep P) $
  *The two possible results*
  $ outcome(Phi,x,r) eqdef &pure(r = unit) or \
    &(exists y. med pure(r=[y]) sep Phi(x,y) sep (exists Q. med (gamma saved Q) sep Q)) $
  *Worker rule*
  $ shared sep offer(Phi) tack.r wp run(a,f,x) post(r. med outcome(Phi,x,r)) $
] <fig-worker>

In @fig-worker the two occurrences of $exists P$ have independent scopes. Try reading the worker rule without the two receipts. The first existential would supply the resource for some job, and the second the specification of a potentially different one.

The invariant stores one input with a receipt. The supplier passes the callback specification through $offer(Phi)$. Only the former must fit the invariant store. A client can change its account of what the job computes without reinstalling the invariant. To issue a receipt it needs a representation of the input. We defer that condition to @base.

A single successful invocation now has a short proof. First open the row, perform the compare-and-swap and close as in @slot. In the winning branch take the receipt with its payload. The worker now holds $exists Q. med (gamma saved Q) sep Q$. We call the pair a grant. The closed specification of the primitive is independent of the provider's account of the callback.

Next unpack $offer(Phi)$ and the grant. In addition to the boxed rule, we have
$ always (gamma saved P) sep (gamma saved Q) sep Q. $
Agreement rewrites the last $Q$ to $P$. The callback rule accepts it. On return, repackage the returned input using the persistent receipt. If we lost, the primitive returned only $emp$ and the program takes the other branch. These are precisely the two alternatives in @fig-worker. In particular success returns the grant. This fact will distinguish the logical result from the bare return value in @race.

This derivation has two useful points of abstraction. A different slot representation need only provide the primitive specification and agreement. A different job needs a provider for the offer. The public proof can be checked without choosing either implementation.

== Reentrant callbacks <reentry>

Make the following two closures capture $a$ and $d$. The worker runs the slot with the job closure as $f$. On a positive natural number the job recurs on its predecessor. All other inputs use the second clause.
#program(```text
worker(x) = tryRun(a, job, x)
job(n+1)  = 1 + job(n)
job(x)    = load(d) ; worker(x) ; return x
```, [The two mutually recursive closures. The second clause of the job is the fallback.]) <fig-jobs>
Put $H eqdef always shared sep always(gamma saved P)$ and $Phi(x,y) eqdef pure(y=x)$. The two proposed contracts for @fig-jobs are
$ &triple(H, worker(x),r. med outcome(Phi,x,r)), \
  &triple(H sep P, job(x),y. med pure(y=x) sep P). $

Assume the group temporarily while checking the bodies. The worker uses a copy of $H$ to convert the job hypothesis into the required offer. The recursive arithmetic clause threads $P$ through the smaller call. In the base clause the load preserves $P$. Frame it around the nested worker, which requires only $H$, ignore the worker's result, and return $x$. Operationally this worker sees the cleared slot. Its public contract is already strong enough for the proof even without predicting failure.

How can the assumptions be discharged? For each call the machine takes one actual step to enter the specified body. The recursive rule of @recursion checks every entry against such a step. Copying a receipt, changing a mask or opening an invariant cannot supply that evidence.

== Through an independently verified library <traversal>

One might try to keep an ordinary collection of recursive hypotheses next to each program proof. A higher-order library exposes a difficulty. Imagine that a tree copier uses a traversal function that takes the copier itself as a callback. For $t=node(xs)$ the machine has an entry step
$ (copy(t),sigma) step (mapop(copy,xs),sigma,[]). $
The traversal library may have been verified before the copier was written. Its proof cannot know the recursive group. But demanding the finished correctness theorem for $copy$ before using $mapop$ would beg the question.

Write $J_hyps$ for the program judgment under a collection of pending specifications. Here we omit the full mask. Define
$ callback_hyps (f,g,R) eqdef
  always forall x. med R wand J_hyps (f(x),lambda y. med pure(y=g(x)) sep R). $
A useful traversal specification, quantified over $hyps,f,g,R,xs$, is
$ callback_hyps (f,g,R) sep R tack.r
  J_hyps (mapop(f,xs),lambda t. med pure(t=node("map"(g,xs))) sep R). $
The first occurrence of $mapop$ describes code. The $upright("map")$ in the postcondition is ordinary list mapping. The traversal uses the callback once per child, passing along the same resource $R$. For the empty list it returns a node with no children and the original resource.

For the copier choose $f=copy$ and $g$ the identity. The entry hypothesis supplies the callback for *every* child. The result is $node(xs)$, the original tree. The library and all callback calls use the very same $hyps$ as the surrounding proof. Specializing $hyps$ to the closed case recovers a familiar rule about $wp$. Quantifying over it is what makes the proof useful during construction of the copier as well.

In Lean this parameter is implicit. A library fixes a world and abstracts over one `[LogicFor w]`. Both a named callback predicate and the conclusion use ordinary `WP` notation. This single choice in the statement determines which applications the theorem supports. A theorem proved only for the completed judgment does not in general give a theorem about arbitrary pending callbacks.

== What remains to be explained? <questions>

*Where can a receipt live?* If an assertion is a predicate on resources, putting it in a resource appears to require the assertion space already to exist. @resources identifies the problem, @signatures constructs the space and @base derives the receipt rules.

*When can a contract depend on itself?* @program defines a semantics of execution, @invariants recovers the invariant rule used at the slot and @recursion proves the rule that discharges the pending contracts. @atomicity examines a protocol that allows a failed compare-and-swap to be retried. The slot itself never retries. In @linking we put the workers on a finite heap and state exactly what the completed proof says about their race.
