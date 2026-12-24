# Modular higher-order specifications

A HeapLang client writes contracts over values, expressions and assertions. It can reuse a callback while its own recursive proof is still open, store that callback with private data, and rely on another library's atomic operations. Each provider proves the operation that crosses its boundary.

| Boundary | Provider proves | Client receives |
|---|---|---|
| [Map](#recursive-callbacks-through-a-separate-map-library) | A traversal law uniform in the caller's assumptions | A way to apply the recursive callback to each child |
| [Lock](#a-spin-lock-with-an-abstract-payload) | A storable invariant and exclusive ownership of a ticket | The same assertion `P` on every successful acquisition |
| [Reference](#a-recursive-pointer-stored-in-a-reference) | A realization rule for the loaded closure | An ordinary boxed callback specification |
| [Counter](#two-workers-and-a-retrying-counter) | A logically atomic state transition | A single commit in which the caller can update ghost state |
| [Job slot](Once.md) | A successful claim transfers a named input | A callback that can re-enter its own slot |
| [Stack](LogicalAtomicity.md) | Logical push and pop on lists | A private round trip and a shared race on one API |

[Proof-state snapshots](../Tests/ExperimentDisplay.lean) check the actual goals below. [The linker](../Examples/HeapLang/Linked.lean) runs a lock, recursive copy, self-reference and a job slot with one code table and one shared heap. The [atomic provider](../Examples/HeapLang/Atomic/Provider.lean) adds three labels for a counter and stack and delegates all other labels to a supplied table.

## Recursive callbacks through a separate map library

Calling copy on a node enters the implementation in one step. The body then maps the same closure over the children. The independently proved traversal needs the callback contract while the very proof of copy is still in progress.

```lean
abbrev Callback [c : Local.Logic] (f : Local.Val → Local.Expr)
    (g : Local.Val → Local.Val) (R : Local.Assertion) : Local.Assertion :=
  ∀ x, { R } (f x) { y => ⌜y = g x⌝ ∗ R }
```

```lean
abbrev MapSpec (m : MapOp) (w : World (lang ρ) A) : Prop :=
  ∀ [LogicFor w] (f : Val → Expr) (g : Val → Val) (R : A) (xs : List Val),
    Callback f g R ∗ R ⊢ WP (m f xs) { t => ⌜t = Val.node (xs.map g)⌝ ∗ R }
```

[The provider](../Examples/HeapLang/Map/Provider.lean) recurses on the list spine. The first `wp_apply` passes `R` to the callback for the head. The second passes the returned `R` to the traversal of the tail. The provider retains the family of triples across both calls. Each call must return `R` for its successor.

```text
□Hf : ∀ x, { R } (f x) { y => ⌜y = g x⌝ ∗ R }
∗HR : R
⊢ WP (f x) { y => ⌜y = g x⌝ ∗ R }
```

[The recursive client](../Examples/HeapLang/Map/Client.lean) imports the interface alone. It specializes the map law to the identity function and simplifies the result by `List.map_id`. Values other than nodes are returned directly. The separate [stateless traversal](../Examples/Map/Interface.lean) uses the identical callback predicate with a different value type, language and physical state. This second instance tests whether library specifications remain independent of heaps.

### Why the extra quantifier matters

`MapSpec` quantifies once over `[LogicFor w]`. Callback and conclusion then share the same environment. Lean infers the current instance when the proof uses the theorem. An already completed program can be imported into this environment. The reverse implication fails in general. [The counterexample](../Tests/Modularity/Uniform.lean) inserts a pending specification that promises false on a value and uses adequacy to rule out exporting it.

The client closes its proof with `recursive_spec` after establishing the code equation for each entry. This uses [Canon soundness](../Noel/Canon/Soundness.lean). The traversal provider never needs to inspect the recursive group.

## A spin lock with an abstract payload

The [spin lock](../Examples/HeapLang/SpinLock.lean) reserves part of the lock word as the holder's ticket. A second heap cell is available for the protected data.

```lean
abbrev locked (a : Val) : PropH := a ↦{2/3} 1
abbrev held (a : Val) : PropH := a ↦{1/3} 1
abbrev body (a : Val) (P : PropH) : PropH := (a ↦ 0 ∗ P) ∨ held a
abbrev isLock (a : Val) (P : PropH) : PropH := inv ns (body a P)
```

| Operation | Caller provides | Caller receives |
|---|---|---|
| `make a P` | `a ↦ 0 ∗ P` and inferred `Storable P P` | A persistent `isLock a P` after allocation |
| `acquire a P code` | The handle and an entry equation | `locked a ∗ P` on return |
| `release a P` | The handle, ticket and `P` | `emp` on return |

In the free branch, CAS can use the full share. Its success leaves one third of the held word in the invariant. A competing thread can prove its failed CAS with that third alone. A holder has the other two thirds. Two holders would exceed a full share. Release recombines both shares before writing zero.

The proof of `tryAcquire` uses total WP for one attempt. The [loop proof](../Examples/HeapLang/SpinLock.lean) can use that result under an ordinary WP. Another physical call justifies a retry. This establishes safety without a starvation-freedom assumption.

### Passing a local callback through storage

The client chooses a payload that contains both linear data and a reusable contract over that data.

```lean
abbrev payload [c : Local.Logic] (P : Local.Assertion) (e : Local.Expr) : Local.Assertion :=
  P ∗ { P } e { P }
```

The [allocation rule](../Noel/Vault/Invariant.lean) can use the initial `P` to choose the representation. A boxed specification remains in a persistent converter. The data still belongs to the invariant until the holder acquires it.

```lean
theorem invoke [LogicFor (world p.code)] (P : PropH) (e : Expr) (a : Val)
    (code : p.code tag a .unit = some (spin tag a)) :
    isLock a (payload P e) ⊢ WP (withLock tag a e) { emp } := by
  unfold withLock
  iintro #HL
  wp_apply (acquire a (payload P e) code) using [] as r ⟨Ht,HP,#Hcall⟩
  wp_apply Hcall using [HP] as v HP
  wp_apply (release a (payload P e)) using [Ht HP] as z Hz
  iexact Hz
```

After acquiring the lock the proof has the following goal.

```text
□HL : isLock a (payload P f)
∗Ht : locked a
∗HR : P
□Hf : { P } f { P }
⊢ WP (f.seq fun x => Expr.store a 0) { emp }
```

The command `wp_apply Hf using [HR] as x HR` transfers the data to the callback. Release needs both the returned data and the ticket. [Negative tests](../Tests/Storage.lean) reject losing the ticket and trying to substitute a completed callback contract for a locally assumed one. They also check that evidence for only one witness of an existential does not automatically authorize every future replacement.

### Combining the lock and a recursive callback

[The linked lock](../Examples/HeapLang/Lock.lean) allocates a lock at `a` and a data cell at `d`. It chooses `P = d ↦ x`. Its callback reads `x`, invokes the recursive copy and writes the result back. A forked worker and its parent each run the same critical section. Both use the same contract. The [non-tail example](../Examples/HeapLang/Recursion.lean) separately shows how to use a recursive result inside a continuation with arbitrary spatial preconditions.

## A recursive pointer stored in a reference

[Landin's knot](../Examples/HeapLang/Landin.lean) allocates a reference, creates a closure capturing that address and stores it back into the same reference.

```lean
def knot (tag n : Nat) : Expr :=
  .seq (.alloc .unit) fun a =>
  .seq (.store a (.closure tag a)) fun _ =>
  dispatch a n
```

After installation, `ref a f` is an invariant containing `a ↦ f`. The atomic read closes that invariant with the unchanged cell. The realization proof uses the code equation and the persistent invariant to turn equality with the loaded value into a boxed contract. The [dispatch client](../Examples/HeapLang/Landin/Interface.lean) sees just the contract.

```text
□Hcall : ∀ n, { emp } (g (Val.nat n)) { v => ⌜v = 0⌝ }
⊢ WP (g (Val.nat n)) { v => ⌜v = 0⌝ }
```

The zero branch returns zero. On input `n+1` the closure loads the reference and calls it on `next n`. Choosing `id` counts down. Choosing `Nat.succ` repeats the positive input. [A three-step cycle](../Tests/Execution.lean) gives a concrete execution of this second case. The safety theorem permits divergence and rules out a wrong return value.

## Two workers and a retrying counter

[The operation](../Examples/HeapLang/Atomic/Interface.lean) promises a logically atomic increment. The [generic loop](../Noel/HeapLang/Modify.lean) reads, computes a candidate and attempts CAS. A failed CAS recovers the right to try again. A successful one commits the new value to the client's continuation.

The [client](../Examples/HeapLang/Atomic/Counter.lean) starts with a freshly allocated counter and a new ghost ledger. Each worker owns a separate zero fragment. The invariant equates the abstract counter with the sum of both contributions. Each worker can change only its own entry from zero to one. The [commit rule](LogicalAtomicity.md#sharing-an-object) lets this change happen exactly when its abstract increment takes effect.

The fork transfers the child's ticket. The parent retains the following context.

```text
□Hs : shared γ b a
∗Hf : ticket γ false
⊢ WP (b.inc a) { v => ⌜result v⌝ }
```

Here `result v` means `v = .nat n` for some `1 ≤ n ≤ 2`. The child may still be running at the main return. [Tests](../Tests/HeapLang/Atomic.lean) reject using the wrong ticket, keeping the child's ticket or obtaining both retry and commit rights. The same logical atomicity rule supports a [stack](../Examples/HeapLang/Atomic/Stack.lean) without a worker ledger.

## Running the programs

```sh
lake build
lake test
```

The [scheduler](../Tests/Execution.lean) constructs a proof of each physical step and each scheduled pool transition. It uses one fresh allocation policy, assigning addresses in increasing order from zero. The [execution test](../Tests/Execution/Programs.lean) explores every scheduling choice for the bounded examples, and uses an alternating schedule for two larger runs. A cutoff means an unfinished execution prefix. A blocked child is an error even after the main thread has returned.

| Check | Observation and failure control |
|---|---|
| Map | Copy 65 ordered trees in the stateless language and HeapLang. Detect a traversal dropping a child. |
| Knot | Run 32 countdowns and an unchanged positive input. Detect a wrong base result and a missing code entry. |
| Lock | Check mutual exclusion on all prefixes through depth 19, detect a forged release and exercise two recursive callbacks under contention. |
| Counter | Explore 987 complete schedules, including 875 with a retry. Removing the retry exposes a lost increment. |
| Job slot | Explore 19,751 complete schedules on four inputs. Check the winner, private read and re-entry. Replacing CAS with a load allows duplicate jobs. |
| Stack | Explore 2,211 schedules for unit, tree and closure payloads. Check both possible orders, retries, results and final contents. |
| Heap | Release two distinct cells, reject a dangling load and run the larger linked example on five fresh addresses. |

The formal [safety and termination results](ProofStatus.md) quantify over legal physical executions including every fresh choice. The bounded runs give concrete witnesses and exercise deliberately faulty variants.
