# Modular higher-order specifications

The design separates **what may enter a shared row** from **when a recursive specification may be used**. Only the provider that crosses one of these boundaries needs the corresponding evidence. A caller writes `{ P } e { v => Q v }`. Each language supplies the interpretation of the call. For example, the [shared machine](../Examples/Shared/Machine.lean) uses `[p : Program]` to pick a code table for the whole module. Entry proofs inspect `p.code`. Calling the resulting specification needs no world argument.

| Boundary | Provider writes | Client receives |
|---|---|---|
| [Map](#recursive-callbacks-through-a-separate-map-library) | One theorem uniform in `σ` for both callback and result | A completed result under `closed w => …` or a reusable law with `[LogicFor w]` |
| [Lock](#a-spin-lock-with-an-abstract-payload) | `Storable P P` at creation and a fixed code on the handle | The same assertion `P` on every successful acquire |
| [Recursive pointer](#a-recursive-pointer-stored-in-a-reference) | A finite descriptor and a guarded realization theorem | The loaded callback specification |
| [CAS](#two-workers-and-a-retrying-counter) | Read and attempt contracts for a linear resource | A retrying increment and a fork rule with an explicit child obligation |

[Proof-state snapshots](../Tests/ExperimentDisplay.lean) check the printed callback, lock, loaded function and worker goals in Lean. The [executable checks](#running-the-programs) exercise both successful paths and deliberate mistakes. The [ledger](ProofStatus.md) tracks the separate mechanization work. [Modular libraries](ModularLibraries.md) combine these mechanisms in a [directory](../Examples/Directory/Client.lean) and a [concurrent job slot](Once.md).

## Recursive callbacks through a separate map library

Consider `copy (node xs)`. Its only entry step invokes `map copy xs`. To prove the call by a library theorem, the theorem must accept a specification of `copy` before that specification has been exported. Feeding a local recursive assumption to a theorem demanding the final WP would be circular.

The [library interface](../Examples/Map/Interface.lean) quantifies over `[LogicFor w]` in `MapSpec`. The callback and the result share the same pending specifications. The caller writes `map_spec Expr.copy id R xs` even inside the recursive body.

```lean
/-- The callback is reusable. Its input R remains linear. -/
abbrev Callback [c : Local.Logic] (f : Local.Val → Local.Expr)
    (g : Local.Val → Local.Val) (R : Local.Assertion) : Local.Assertion :=
  □ ∀ x, { R } (f x) { y => ⌜y = g x⌝ ∗ R }
```

This [callback](../Examples/Map/Callback.lean) is also used verbatim by the [HeapLang traversal](../Examples/HeapLang/Map/Interface.lean). The following library type specializes it to the small tree machine.

```lean
variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]

variable (m : MapOp) (w : World (lang m) A)

/-- Both calls use the same hypotheses, including in a recursive proof. -/
abbrev MapSpec : Prop :=
  ∀ [LogicFor w] (f : Tree → Expr) (g : Tree → Tree) (R : A) (xs : List Tree),
    Callback f g R ∗ R ⊢ WP (m f xs) { t => ⌜t = Tree.node (xs.map g)⌝ ∗ R }
```

[The program judgment](../Noel/Canon/Hypotheses.lean) accepts pending specifications. With no assumptions the claim reduces to ordinary WP. With assumptions `S` the claim is membership in the least closure `sat w S`. The [empty closure theorem](../Noel/Canon/Soundness.lean) identifies the two descriptions when `S` is false. A single proof of each rule covers return, certified steps, completed specifications and linear sequencing. In a local cut the main residual is plugged back into the evaluation context. A single continuation is retained.

[The provider](../Examples/Map/Provider.lean) recurses on the list spine. Its two `wp_apply` calls transfer the same resource through the head and the tail. The first call returns the resource required by the second. Carol frames persistent premises from the intuitionistic context and splits off only the named spatial arguments.

[The client](../Examples/Map/Client.lean) imports the interface alone. Its proof is parametric in the code of `map`. It specializes the theorem to the identity function and uses `List.map_id`. No induction on the recursive tree is involved. `Carol.recursive_spec` checks the physical entry step, supplies a reusable callback contract with the original spatial precondition and discharges the entire group through `wp_group`. [Linking](../Examples/Map.lean) supplies the concrete traversal theorem. An ordinary caller does not supply the hypotheses.

### Why the extra quantifier matters

Every seed belongs to its own closure, even a seed promising safety for an unimplemented call. Only the group theorem checks that the seed makes real progress. There is no conversion from an arbitrary local claim to a completed WP. The [scope tests](../Tests/Hypotheses.lean) apply a completed specification in a local proof and reject the reverse call. The [counterexamples](../Tests/Modularity/Uniform.lean) prove that unrestricted export and unfolding would each contradict adequacy.

A completed theorem about a callback cannot be applied to an unfinished callback on that evidence alone. Quantifying over `[LogicFor w]` lets the provider prove one theorem for every caller’s assumptions. Completed WP facts can enter any proof by `Hypotheses.known`. Recursive total specifications require a separate decreasing argument.

### Proof status

The callback packaging, abstract body of `copy`, continuation rule and [Canon soundness](../Noel/Canon/Soundness.lean) are checked. See the [proof ledger](ProofStatus.md).

## A spin lock with an abstract payload

The [lock](../Examples/Shared/SpinLock.lean) works for an arbitrary semantic assertion `P`. Its library asks for one bank for the physical word and another for the ticket. Here is the entire shared state.

```lean
abbrev free (P : PropS) : PropS := pt 0 ∗ locked ∗ P
abbrev body (P : PropS) : PropS := free P ∨ pt 1
abbrev isLock (P : PropS) : PropS := inv ns (body P)
```

There are three distinct obligations.

| Operation | Caller provides | Caller receives |
|---|---|---|
| `make P` | Free word, ticket, `P` and inferred `Storable P P` | A persistent `isLock P` after allocation |
| `acquire P code` | `isLock P` and the linked entry equation | Ticket and `P` on return |
| `release P` | `isLock P`, ticket and `P` | `emp` on return |

The [allocation rule](../Noel/Vault/Invariant.lean) uses `inv_alloc_from`. In the free state the initializer has `P`. It can remember reusable information supplied by `P` when choosing the stored representation. The held state `pt 1` has an exact interpretation even before it is established. Both branches can be restored on future visits. The same rule works when the initial state is [the right branch](../Tests/Storage.lean). Neither branch has a special role in inference.

A represented assertion supplies its usual code. For a boxed specification we choose truth, keeping the reusable fact in the converter. Separating conjunction combines these choices. This distinction matters for the [client](../Examples/Lock.lean).

```lean
inductive Payload
def payloadName : Name Payload := ⟨0⟩
variable [InG resources Payload Memory]

abbrev dataWord : PropS := own payloadName (Memory.fragment 1)
abbrev payload [c : Local.Logic] (P : Local.Assertion) (f : Local.Expr) : Local.Assertion :=
  P ∗ □ { P } f { P }
```

The data remains linear. After acquisition, `wp_apply Hf using [HR] as x HR` spends that data and obtains it back. The client retains the ticket for release. The callback can be an arbitrary expression with this contract. The callback assertion itself never enters the syntax of stored formulas. Its reusable meaning is attached to the handle, so this design does not enforce secrecy of the boxed fact.

[Regression tests](../Tests/Storage.lean) require automatic packing of ownership paired with a boxed WP. They reject synthesis for an unknown assertion and a bare WP, and reject a release that omits the ticket. A library can expose a lock over any semantic `P`. Constructing one requires packing evidence. Noel supplies no blanket instance for arbitrary linear higher-order state.

[Atomic access](../Noel/Program/Invariant.lean) keeps the closing capability in a linear frame during the step. `tryAcquire` proves TWP for a single CAS. `spinBody` uses that theorem under a WP goal for a loop that can retry forever. `release` opens the invariant around one physical store. All three proofs work directly with the lock and its body. [Carol](Carol.md#opening-an-invariant-at-an-atomic-operation) checks the mask and uses the registered atomicity certificates.

### Passing a local callback through storage

The [lock client](../Examples/Lock.lean) packages `dataWord ∗ □ { dataWord } f { dataWord }` with `register f`. The types of both `register` and `invoke` bind the caller’s assumptions, so the callback keeps them across storage and retrieval.

```lean
variable [LogicFor (world p.code)]

theorem register (f : Expr) :
    pt 0 ∗ locked ∗ payload dataWord f ⊢ |={⊤}=> isLock (payload dataWord f) := by
  exact make (payload dataWord f)

/-- Acquire and release use completed contracts. Hf uses the caller's assumptions. -/
theorem invoke (code : p.code tag 0 = some (spin tag)) (f : Expr) :
    isLock (payload dataWord f) ⊢ WP (withLock tag f) { emp } := by
  unfold withLock
  iintro #HL
  wp_apply (acquire (payload dataWord f) code) using [] as v ⟨Ht,HR,#Hf⟩
  wp_apply Hf using [HR] as x HR
  wp_apply (release (payload dataWord f)) using [Ht HR] as z Hz
  iexact Hz
```

The acquire and release contracts have already been proved. Carol can use them under any assumptions. During release it unfolds the transparent `payload` to match the ticket, the returned data and the persistent facts. No separate unfolding command is needed.

[The linked program](../Examples/Shared/LinkedLock.lean) calls `invoke code f` directly in both threads. [The negative case](../Tests/Storage.lean) deliberately specializes `invoke` to the empty environment and tries to use it with a local handle. The call fails. Applying `invoke code f` directly inside the uniform proof succeeds. Boxing grants repeatability with the same assumptions. It cannot establish the callback's progress premise.

The choice of code has a lifetime. A conversion must accept **every** future value satisfying its public `P`. One observed witness of `∃ n, P n` usually supplies information for only that `n`. A common source of evidence for every index gives a representation of the whole family. [The replacement proof](Interface.md#replacing-a-stored-callback) uses this rule to change the index under the same invariant while returning the original resource.

### Combining the lock and a recursive callback

[The linked lock](../Examples/Shared/LinkedLock.lean) installs a completed non-tail recursive contract alongside a linear data resource. Its two threads receive the same persistent handle. Each must retrieve the data before invoking the callback. The caller supplies only `dataWord ⊢ WP f { dataWord }`. It has no registration class, syntax tree or recursion parameter to construct. `linked` specializes this contract to a callback at a second physical address. Its `Safe` conclusion requires progress for every thread. The pure result is intentionally unconstrained.

[The tactic regressions](../Tests/Hypotheses.lean) also check a contract about an entire sequence, a pure result, empty preconditions and one-way import of a completed WP under hypotheses. `wp_apply` follows the language's evaluation frames from the innermost call outwards. It commits only after proving the precondition at a matching position, so a single contract can cover multiple nested calls. [Search tests](../Tests/Focus.lean) exercise both partial and total goals.

## A recursive pointer stored in a reference

[Landin's knot](../Examples/Landin.lean) starts with an arbitrary cell value `s`. The program stores the address `f`, loads it and calls the loaded address on `n`. The body at zero returns zero. The body at `n + 1` loads the cell again and calls the result on `next n`. The function has no direct call to `f`.

The reference is private after the initial store. Its invariant is `inv ns (∃ g, pt g ∗ ⌜g = f⌝)`. The private predicate `loaded f g` pairs `g = f` with the reference handle. It can itself be installed in an invariant.

1. `fetch` opens the invariant for one physical load and restores it before returning the equality.
2. `checkBody` takes cases on the argument. At a successor it calls `fetch`, rewrites the loaded address and consumes the local callback assumption. Carol lifts the ordinary `fetch` contract into the current proof automatically.
3. `call` checks all physical entry equations and closes the family through `Canon.recursive`. Only then does `realize` derive the reusable semantic contract `ReturnsZero g` from that private predicate.
4. `loadCallback` combines a fresh load and realization. The [separately compiled client](../Examples/Landin/Interface.lean) assumes only `WP Expr.load { f => ReturnsZero f }`. It cannot refer to the descriptor, the implementation or the local induction hypothesis.
5. `run` connects a physical store, logical installation and that client. `linked` starts from compatible authority and fragment at `s`, supplies an actual code table and concludes `Safe` via the [shared initialization rule](../Examples/Shared/Machine.lean).

After the load, the client sees the following proof state.

```text
□Hcall : ∀ n, { emp } (g n) { v => ⌜v = 0⌝ }
⊢ WP (g n) { v => ⌜v = 0⌝ }
```

The parameter `next` is arbitrary. Choosing `id` on the predecessor counts down. Choosing `Nat.succ` repeats every positive input. Neither the invariant nor the partial proof needs a well-founded measure. Only the former example could justify termination by this measure. The benchmark has one fixed code address in a private cell. Replacement by unknown extensions would require a new agreement protocol.

The [reference provider](../Examples/Landin.lean) and its client are checked through physical adequacy. The contract establishes safety and a result on return. It permits divergence.

## Two workers and a retrying counter

The [retry algorithm](../Examples/Counter/Retry.lean) is independent of the store, the ghost state and the number of workers. A provider instantiates a linear precondition `R` and a postcondition `Q`. A load preserves `R`. Compare-exchange returns the observed word `seen`. Its postcondition is `Q (n + 1)` when `seen = n` and `R` otherwise. This is the entire dependency of the recursive proof on the protocol. In the [concrete provider](../Examples/Counter/Protocol.lean), the resource inside a single atomic step is governed by the smaller mask `E`.

```lean
theorem casRow (E : CoPset) (i : Bool) (n : Nat) :
    closed (world p.code) =>
      row ∗ ticket i ⊢
        WP (Expr.cas n (n + 1)) @ E { seen => row ∗ exchange i n seen }
```

The public operation restores the full mask. A caller sees `WP (Expr.cas n (n + 1)) { v => outcome (ready i) (done i) n v }`.

The [two-worker instance](../Examples/Counter/Protocol.lean) gives each worker a distinct fragment at zero. The invariant owns the physical word and both authoritative values `a,b ∈ {0,1}`. The word equals `a + b`. Each worker's precondition consists of a shared invariant and its fragment. Its success postcondition returns a fragment at one and the range of its own result.

| Step | What happens to the invariant | What the worker keeps |
|---|---|---|
| Load | Open and close unchanged | Ticket and a possibly stale observation |
| Failed CAS | Compare against the current sum and close unchanged | The same zero ticket, allowing a retry |
| Successful CAS | Advance one bit and write the new sum | Receipt at one and a result in `[1,2]` |

The concrete CAS proof splits before performing the physical operation while the row is open. In the success case it knows comparison must succeed. It uses `mark` to update the worker's authority and fragment together. The atomic step closes the invariant with the new sum. The failure case never invokes `mark`. The callback for retry is used after closing the invariant, so separate physical steps may interleave.

[The program](../Examples/Counter.lean) forks the first worker and immediately runs the other. `wp_fork` requires the entire child WP at the full mask and the world's designated child postcondition. A separate `ForkStep` certificate checks the exact fork list. The returned parent value tells us nothing about child completion. The main worker can return either one or two. `linked` claims safety for both threads at all finite prefixes and this range for the main result. It provides no join, fairness or termination guarantee.

[Negative tests](../Tests/Modularity.lean) reject the wrong worker's ticket, an omitted ticket and reuse of the transferred ticket. `stuckChild` proves directly from the operational semantics that an unresolved fork is unsafe even with the trivial parent postcondition. The worker update, fork, store and physical safety proofs are [checked](ProofStatus.md).

The protocol is specific to the success and failure interface above. It does not yet offer a general logically atomic triple for arbitrary client continuations.

## Running the programs

After `lake build`, run `lake env lean --run scripts/Modularity.lean`. The [executable transitions](../Tests/Execution.lean) operate on the same Lean expressions and code tables used by the clients. A generated expression step contains an inhabitant of `Step`. A scheduled move contains a proof of `Language.PoolStep`. The [driver](../scripts/Modularity.lean) uses no program-logic rules. CI runs both the driver and the independent axiom audit.

| Case | Observations with the checked-in bounds | Broken variant |
|---|---|---|
| Recursive map | All 65 ordered trees with zero to five edges preserve shape and visit each node once. | A provider dropping a child changes the shape. |
| Landin | Inputs 0 through 31 count down to zero through the stored address. An unchanged positive argument cycles. | A wrong base returns one. An unlinked pointer blocks. |
| Lock | Two callers, each running a returning callback. At depth 17 there are 546 completed schedules, 510 with contention, and 8,968 live prefixes. | A separate thread releasing without acquiring fails the owner check. |
| Counter | 987 completed schedules within 20 steps, 875 after a failed CAS. The pair of results is either `(1,2)` or `(2,1)`. The final word is always two. | Omitting the retry loses an increment. A bad child is detected even after parent return. |
| [Job slot](Once.md) | 12,676 complete schedules over four inputs. Either worker can win. The job re-enters the empty slot before returning. | Replacing CAS with a load releases two jobs. An absent callback blocks a filled slot. |

A separate alternating schedule runs the [linked recursive lock client](../Examples/Shared/LinkedLock.lean) with input five. Both threads finish. The monitor observes twelve entries at the callback address, each made by the thread that currently holds the lock. This trace is independent of the depth-17 enumeration.

Counts distinguish scheduling choices even when they reach the same configuration. A thread with neither a value nor a move blocks the whole test. The explorer checks for blocked and finished pools before recording a live prefix at the fuel bound. It checks the owner at each acquire and release, including on unfinished prefixes. It counts no such prefix as a successful termination. The positive-input [cycle certificate](../Tests/Execution.lean) exhibits three physical transitions back to the starting expression and state.

These are bounded observations. The explorer's enumeration completeness and its event annotations have no general proof. Transition witnesses check the individual moves. The logical claims about all finite prefixes still depend on the [proof ledger](ProofStatus.md).
