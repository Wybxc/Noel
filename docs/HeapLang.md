# Verifying heap programs

A freshly allocated address comes with the full right to read, write or release its cell. In this example the only proof command that names the address is `wp_alloc`. The next commands identify their inputs by the name of the spatial hypothesis.

```lean
import Noel.HeapLang
open Noel Noel.HeapLang Noel.Carol Jingle.BI
open scoped Noel.Carol.Local

def roundTrip (v : Val) : Expr :=
  .seq (.alloc .unit) fun a =>
  .seq (.store a v) fun _ =>
  .seq (.load a) fun result =>
  .seq (.free a) fun _ => .ret result

section
variable [m : Model] [p : Program] [LogicFor (world p.code)]

theorem roundTrip_spec (v : Val) :
    emp ⊢ TWP (roundTrip v) { r => ⌜r = v⌝ } := by
  unfold roundTrip
  iintro _
  wp_alloc a as Ha
  wp_store Ha
  wp_load Ha
  wp_free Ha
  wp_ret
  ipureintro
  rfl
end

section
local instance : Model := singleHeap
local instance : Program := ⟨Code.empty⟩
local instance : LogicFor (world Program.code) := .closed

theorem roundTrip_runs (h : State) (v : Val) :
    (lang Code.empty).Total (roundTrip v) h (fun r => r = v) :=
  total h (roundTrip_spec v)
end
```

The first theorem works in any linked model and code table. The second theorem chooses the smallest layout and an empty code table. Its statement mentions only the machine. It covers every finite starting heap, every possible fresh address and every schedule.

## Choosing a permission

Write `a ↦ v` for a full cell and `a ↦{q} v` for a rational share with `0 < q ≤ 1`. Two shares at the same address must agree on the stored value, and their sum must be at most one. A syntactic request for zero or a negative fraction is inconsistent. The empty resource is `emp`. An address is a tagged value `Val.loc l`. A number or a closure cannot satisfy points-to.

| Instruction | Required input | What the command does |
|---|---|---|
| `wp_alloc a as Ha` | None | Bind a fresh returned address and give `Ha` full ownership. |
| `wp_load Ha` | Any share | Substitute the observed value and keep the share. |
| `wp_store Ha` | Full | Replace the stored value and retain full ownership. |
| `wp_free Ha` | Full | Release the address and consume `Ha`. |
| `wp_cas Ha` | Full | Substitute the observed value. The new contents depend on equality with the expected value. |
| `wp_cas_fail Ha with h` | Any share and a proof of mismatch | Keep the share unchanged. |
| `wp_fork Hchild` | A proof of the child at the full mask | Transfer it and continue in the parent. A total goal requires a total child. |
| `wp_pures` | A leading sequence whose left side is a return | Resume as many such sequences as possible. |
| `wp_call eq` | The equation at the current closure's code label | Take one physical call step. Recursive calls require their own justification. |

[The tactics](../Noel/HeapLang/Tactics.lean) apply [ordinary rules](../Noel/HeapLang/PrimitiveLaws.lean). They reuse Carol's certified focus and work at non-default masks. Selecting a different cell or a half share for a write [fails without using the hypothesis](../Tests/HeapLang/Frontend.lean).

```lean
import Noel.HeapLang
open Noel Noel.HeapLang Noel.Carol Jingle.BI
open scoped Noel.Carol.Local
variable [m : Model] [p : Program] [LogicFor (world p.code)]

example (a v u : Val) :
    a ↦ v ⊢ WP (Expr.seq (.load a) fun _ => .store a u) { a ↦ u } := by
  iintro H
  ihave ⟨Hl,Hr⟩ := split_read a v $$ [$H]
  wp_load Hl
  ihave H := join_read a v $$ [$Hl $Hr]
  wp_store H
  iexact H
```

The [parallel example](../Examples/HeapLang/Cells.lean) gives one half to a child and retains the other. Both threads terminate. Since there is no join operation, the parent cannot recover the child's share just by spawning it. The [counterexample](../Tests/Heap.lean) uses the second share as a frame to disprove a change of value with only half the permission.

## What runs

[Values](../Noel/HeapLang/Syntax.lean) include unit, numbers, locations, closures and finite trees. A closure `.closure tag capture` packages a label and an arbitrary value. The code table maps a label, its captured environment and an argument to an optional body. A body may invoke itself, call a value supplied by a client, or load a function from the heap. CAS compares finite values structurally, including closure labels and captured values. It returns the observed value on either outcome.

The language uses administrative normal form. Operands are values and `.seq e k` evaluates `e` before entering its continuation. Lean functions represent continuations and code bodies. There is no parser for a separate source language. [Small-step semantics](../Noel/HeapLang/Semantics.lean) models sequentially consistent interleaving. A missing label, a call to a non-function, or access to an unallocated address is stuck. An allocator may reuse an address after release. A stale address carries no ownership.

## Where the proofs meet

* The [finite map](../Noel/Ghost/Heap/Map.lean) is shared data. The physical semantics can use it without importing WP, Vault or ownership. A [dependency test](../Tests/HeapLang/Semantics.lean) checks this boundary.
* [Ghost.Heap](../Noel/Ghost/Heap.lean) is independent of programs. It provides a named heap interpretation, local shares and frame-preserving changes for any location and value types. Updating a map needs decidable equality on locations. Logical agreement does not require executable equality on the stored values.
* The [model](../Noel/HeapLang/Model.lean) requests one heap bank through `InG`. A client can link further ghost state. A location is an address inside that bank, independent of the bank's ghost name.
* [`twp_primitive`](../Noel/Program/Rules.lean) requires physical progress and a proof for each successor. For allocation, a bound on the finite map supplies progress. The update proof then handles an arbitrary fresh location chosen by the machine. The same theorem gives the [other primitive laws](../Noel/HeapLang/PrimitiveLaws.lean), including read-only access with a fractional share.
* [Adequacy](../Noel/HeapLang/Adequacy.lean) constructs the actual initial pool. Use `safe` or `total` when a program allocates its own footprint. Use `safeFrom` or `totalFrom` with an explicitly compatible initial fragment or extra ghost resources.

## Four libraries on one heap

[The linker](../Examples/HeapLang/Linked.lean) gives all four libraries the same closure table, the same finite heap and one layout with two banks. The physical heap accounts for all cells, including the lock ticket and the job's private input. The second bank records agreement on a named assertion.

| Library | What crosses the interface | Checked result |
|---|---|---|
| [Recursive map](../Examples/HeapLang/Map/Client.lean) | A closure and an arbitrary linear resource. The client sees the [map contract](../Examples/HeapLang/Map/Interface.lean) independently of the [provider](../Examples/HeapLang/Map/Provider.lean). | A tree is copied with its shape, leaves and resource preserved. Each recursive entry takes a physical call step. |
| [Landin's knot](../Examples/HeapLang/Landin.lean) | A loaded closure with a boxed result contract. Its environment contains the new address into which it is written. | If the call returns, the result is zero. With `next := id` the program counts down. With `next := Nat.succ` positive inputs repeat. |
| [Spin lock](../Examples/HeapLang/SpinLock.lean) | A persistent lock handle, a linear ticket and the protected assertion. | The holder owns two thirds of the held word. Two tickets conflict. The invariant's remaining third permits a failing CAS. Release combines the shares before writing. |
| [Concurrent job slot](../Examples/HeapLang/Once.lean) | Two consumers share a handle. A successful CAS transfers the named private resource before the [reentrant call](../Examples/HeapLang/Once/Client.lean). | The winning closure can read the separate data cell. Two successful outcomes at one key imply duplicate full ownership of that cell. |

The [lock client](../Examples/HeapLang/Lock.lean) stores a contract for copying a tree in place, along with the tree's data cell. The parent and child both enter this critical section. The parent then constructs the knot and uses the result as the private input to a new job slot. Finally it copies the main consumer's result. There is no join between phases. A child may still be running while the parent allocates more cells.

```lean
import Examples.HeapLang.Linked
open Noel.HeapLang Noel.HeapLang.Linked

example (h : State) (tree input : Val) (n : Nat) :
    (lang (code id)).Safe (combined tree n input) h
      (fun r => r = .unit ∨ r = .node [input]) :=
  combined_safe id h tree n input
```

The result distinguishes an empty slot from a job returning unit. The latter returns `.node [.unit]`. Safety covers all reachable threads. The main result condition applies on return. There is no claim of starvation freedom, successful completion under every schedule, or an execution history theorem about which worker won.

[Concrete uses](../Tests/HeapLang/Linked.lean) include both a terminating base case and a cyclic program. The [proof dependency check](../Tests/Modularity/Integration.lean) follows the combined proof through the four libraries, actual instructions, invariant installation, recursive closure and physical adequacy. HeapLang and a separate stateless tree language share the [same callback assertion](../Examples/Map/Callback.lean).

For a retrying operation with a single abstract state change, continue with [logical atomicity](LogicalAtomicity.md). The counter uses the same finite-map library twice, for physical addresses and an independent ghost map of worker contributions.
