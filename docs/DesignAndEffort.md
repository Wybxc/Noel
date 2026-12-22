# Design and effort

This document separates the model decisions from their implementation. The [design](Design.md) gives the constructions. The [proof ledger](ProofStatus.md) records what Lean has checked.

**Design** determines the meaning of a specification, the admissible resources, the progress argument or the statement that relates proofs to execution. **Effort** includes finding intermediate lemmas, organizing proofs, implementing the chosen constructions, extending examples and improving tactics. Choosing a useful induction invariant inside an already specified simulation counts as effort.

The original criterion is met. The checked code connects actual programs to physical safety and gives a separate strong-termination theorem. The next test is whether independently verified libraries can share these guarantees without exposing the global layout or recursive closure to clients.

## Fixed decisions

| Question | Decision | Evidence available now |
|---|---|---|
| Which interface owns logical meaning? | A native complete BI. Persistence, weakening and updates are separate. Only Carol adapts the upstream proof mode. | [Native model](../Noel/Core/BI.lean) and [dependency test](../Tests/Boundary.lean) |
| How do open predicates vary with context? | Use function spaces with pointwise BI and substitution by precomposition. | [Fibered predicates](../Noel/Core/Fiber.lean) and [WP substitution](../Noel/Program/WP.lean) |
| How do masks vary? | Both endpoints live over the current context. The store supplies a world update in that fiber. | [Swapping branches](../Tests/Updates.lean) |
| Which substitutions preserve recursion? | Require a commuting square. Use `FP.over` for automatic substitution on parameters while retaining every recursive query. | [Lost-edge counterexample](../Tests/Indexed.lean) |
| How does a program act on predicates? | Use one natural lifting with linear postcondition transport, evaluated at `Unit` for both public WPs. | [Input-dependent frames and values](../Tests/Lifting.lean) |
| What is a contract? | A BI assertion. A triple is a wand into the local WP or TWP. Boxing is explicit. | [Two calls, a retained frame and a stored-data eliminator](../Examples/Twice.lean) |
| How is the interpretation selected? | A lexical `Logic` instance supplies the world and proof stage. The mask sits on the call. | [Client guide](Carol.md), [scope tests](../Tests/Local.lean) and [proof-state tests](../Tests/Display.lean) |
| What executes an unknown function? | The physical code environment supplies the step. A logical assumption appears only in a client proof. | [Missing-entry proof and provider/client composition](../Examples/Cell.lean) |
| What replaces later for program recursion? | A greatest fixed point of the positive step operator, with a least closure internal to group proofs. Only a real step exposes a recursive hypothesis. | [Generic unfolding](../Noel/Program/WP.lean) and [checked non-tail body](../Examples/Recursion.lean) |
| What does a stored assertion contain? | A strictly positive code over a previously fixed user resource. A dependent witness equates its denotation to the chosen body. | [Code and interpreter](../Noel/Vault/Representation.lean) and [synthesis tests](../Tests/Vault.lean) |
| How is an abstract payload protected? | Pack it once at allocation. A handle keeps the selected code and boxed conversions. Access takes only the semantic assertion. | [Lock and callback client](Modularity.md#a-spin-lock-with-an-abstract-payload) |
| How does a recursive callback cross a library boundary? | The provider quantifies over one stage shared by callback and result. A completed theorem can be used at any stage. | [Interface](../Examples/Map/Interface.lean) and [separate client](../Examples/Map/Client.lean) |
| How do we realize a stored recursive function? | Store the address and equality, close the invariant after load, then use a separately guarded entry family. | [Reference and client](Modularity.md#a-recursive-pointer-stored-in-a-reference) |
| How do concurrent retries preserve ownership? | The attempt returns the original linear precondition on failure. Fork transfers one verified child WP. | [Counter protocol](Modularity.md#two-workers-and-a-retrying-counter) |
| How can the resource exist without a recursive domain equation? | The table and agreement components hold codes. Their carrier is fixed before forming semantic assertions. | [Concrete representation and initial validity](../Noel/Vault/Resource.lean) |
| How do invariants interact with steps? | One table, one enabled mask, finite disabled support and a linear restoration wand. A scheduled step returns the state and restores its mask. | [Token operations](../Noel/Vault/Resource.lean) and [the exact update](../Noel/Vault/Update.lean) |
| What is the theorem about execution? | All finite schedules have progress for each thread, and a returned main value satisfies its pure postcondition. | [Physical statement](../Noel/Program/Adequacy.lean) and [closed instantiation](../Examples/Closed.lean) |
| What must a proof mode do? | Reuse IPM, preserve masks and the correctness mode, and display the original triples after a call. | [Thin macros](../Noel/Carol/Tactics.lean) and [negative tests](../Tests/Carol.lean) |

## Three checked interfaces

### 1. The body of a non-tail recursive function

The question is whether the local hypothesis can be used under a continuation while keeping resources. A tail-recursive self-loop would miss this problem. The test function returns zero at zero and otherwise calls itself, then increments the result.

The first version of the pure-step interface only targeted the final WP. The body of a group needs the same operation targeting its local closure. The implementation now proves `step_pure` for an arbitrary successor family. The ordinary `wp_pure_step` follows by unfolding. Trying to discharge the pure transition premise also revealed an unwanted spatial argument on a general BI. The final operator checks progress additively and uses ordinary implication for the step fact. The state, resources and child threads remain spatial.

The [body theorem](../Examples/Recursion.lean) takes no recursive theorem as an argument. [Canon soundness](Design.md#group-soundness) uses the candidate `C ∧ F(C)`. A client never supplies this candidate. [The traversal experiment](Modularity.md#recursive-callbacks-through-a-separate-map-library) quantifies over a proof stage so a recursive client can use a separately compiled provider. The [new binder](ModularLibraries.md#uniform-partial-correctness) makes the stage implicit.

### 2. A concrete store with a fresh-name policy

A bare record of invariant laws would leave the existence of a suitable provider unresolved. The carrier, composition, unit, validity, core, initial element, token injections and authority are now Lean definitions. There are no admitted data fields. Graphs are predicates over keys and payloads. A valid graph has finite key support and agrees on each key. Graph union needs no test of equality between functions of type `Nat → Formula U`.

At allocation, a valid frame beside an authoritative table can contain handles only for rows already in that table. Its disabled names have finite support. Choose a name in the infinite namespace outside both finite supports. The new agreement singleton cannot conflict with framed handles. The new disabled singleton cannot conflict with framed disabled tokens. Enabled counts and the user component are unchanged. The same argument for a saved family avoids the framed saved keys.

There is a specific reason to require finite disabled support. Allowing a frame that owns every disabled name would make the allocation update false. Enabled counts may have infinite support because allocation leaves them unchanged. [The validity definition](../Noel/Vault/Resource.lean) enforces this asymmetry.

Opening uses the enabled singleton to rule out an already-open row. Closing uses the disabled singleton to rule out an already-closed row. New rows may be inserted in between. Stable lookup comes from the agreement handle. The [store](../Noel/Vault/Update.lean) proves both access and allocation.

### 3. From a real initial element to a physical result

The [one-cell model](../Examples/Closed.lean) has a fully checked user RA. Its two slots are an authority for the state interpretation and an exclusive view for the client. Both must name the same value when present. The identity example starts with authority alone. The provider's physical code equation establishes the callback specification. The linked client uses that specification twice.

[Vault.start](../Noel/Vault/Resource.lean) is valid for any valid user resource. `start_pool` splits its fields into the empty authoritative graph, the everywhere-one enabled count and the user injection. The table witness is the empty list, whose row fold is `emp`.

[Cell.closed](../Examples/Closed.lean) instantiates the whole chain with a single store and world. Its external premises specify code and physical inputs. `Cell.totalIdentity` also proves strong termination for one resolved call. The [pool argument](Roadmap.md#strong-total-correctness) covers every scheduling choice.

## Work left inside the design

| Work | Fixed input and expected output |
|---|---|
| Named resources | Migrate worker contributions and tickets to [typed names](ModularLibraries.md#named-first-order-ownership). Keep client contracts independent of the product layout. |
| Recursive providers | Promote the [lexical stage binder](ModularLibraries.md#uniform-partial-correctness) and derived rules. Keep the existing closed interpretation and progress check. |
| Stored operations | Package [signature sums and emitters](ModularLibraries.md#extensible-ownership-of-formulas). Keep [the two checked assemblies](../Studies/Modularity/Reorder.lean) working as more operations are added. |
| Concurrent examples | Extend the [integrated registry](ModularLibraries.md#the-combined-experiment) to two forked callers. Reuse the existing physical safety theorem. |
| Strong termination | Expose a decreasing measure for recursive groups. Use the existing total-adequacy theorem on terminating forked clients. |
| Language engineering | Generalize the one-cell load, store, fork and CAS rules to the selected heap. The language implements the same reduction interface. No new WP is needed. |
| User experience | Improve contract elaboration and context selection as concrete libraries motivate them. The names and heuristics of future tactics are not semantic commitments. |

The [promotion criteria](ModularLibraries.md#promotion-order) distinguish these engineering steps from research on more general presentations and stronger recursive rules. Run `lake build` and `python3 scripts/check.py --strict` for the foundation, then `lake build Studies` for the new interfaces. Existing client statements must keep the same logical premises.

## Scope of the decision

The proof ledger covers concurrent safety and the strong-termination theorem. The [longer-term research program](Roadmap.md) extends total correctness and addresses fairness, liveness and weak memory. They share the assertion language and the small-step interface. Each requires a precise execution property and a separate soundness argument. Arbitrary same-world semantic storage and unrestricted negative recursion remain outside the design. [Section 13](Design.md#comparison-with-iris) records the trade-offs for library authors.

Portability means that the specified constructions can be expressed with higher-order predicates, well-founded code trees and external fixed points. [The HOL exploration](HOL.md) records the proposed representation and the first executable checks. The generic equality used by `Rep.transport` is replayed in HOL4. The complete port remains future work.
