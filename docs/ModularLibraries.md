# Modular libraries for Noel

A library states what it needs in terms of semantic assertions. A linker chooses one resource signature. The same membership evidence controls allocation, ordinary ownership and any assertion-valued arguments. A recursive library can take a callback proved under the current hypotheses.

The implementation builds on [checked pool adequacy](https://github.com/Wybxc/Noel/commit/cdff41d). All three interfaces ship with `import Noel`. The [axiom audit](ProofStatus.md#reproduce-the-audit) and `lake test` include their linked examples.

| Question | Decision | Test that can refute the design |
|---|---|---|
| Can two libraries independently ask for the same algebra? | A role selects a bank of names. `InG` is inferred from the layout. | Two exclusive fragments at the same numeric index and distinct roles must be compatible. |
| Can a resource store statements about other resources? | Form positive codes first. Instantiate the algebra on those codes afterwards. | A saved family contains receipts. A separate operation combines two such endpoints in a reordered layout. |
| Can a library accept a callback whose proof is in progress? | Bind the interpretation once around the entire law. Use the same interpretation for the callback and result. | Apply a separately compiled traversal and a higher-order lock under arbitrary assumptions. Reject unconditional export. |
| Can these choices coexist? | Keep a name, a reusable callback contract and the caller's actual resource distinct. | Derive a physical result from an empty client context, with no assumed traversal, receipt or callback law. |

[Which parts depend on Fiber?](FiberAndLibraries.md) compares ordinary substitution, changes of resources, language inclusions and recursive assumptions.

## Start with the client

The running program satisfies the equation `copy(t) = map(copy, children(t))`, where `map` returns a tree node. The machine takes one physical step from `copy` into its body. At this point the recursive callback is available locally. The implementation of `map` only recurses on the list spine.

The [provider's contract](../Examples/Map/Interface.lean) is the following excerpt.

```lean
variable (m : MapOp) (w : World (lang m) A)

/-- Both calls use the same hypotheses, including in a recursive proof. -/
abbrev MapSpec : Prop :=
  ∀ [LogicFor w] (f : Tree → Expr) (g : Tree → Tree) (R : A) (xs : List Tree),
    Callback f g R ∗ R ⊢ WP (m f xs) { t => ⌜t = Tree.node (xs.map g)⌝ ∗ R }
```

`Callback f g R` means `∀ x, { R } (f x) { y => ⌜y = g x⌝ ∗ R }`. Each triple already includes a box. The provider can keep the whole family with `#Hf`. Each call consumes and returns its own `R`. In the [provider](../Examples/Map/Provider.lean), the first `intro` brings the instance into scope together with the program arguments. The two calls are ordinary Carol commands.

```lean
    wp_apply Hf using [HR] as y ⟨%hy, HR⟩
    wp_apply ih using [HR] as ys ⟨%hys, HR⟩
```

The [recursive caller](../Examples/Map/Client.lean) writes `have call := map_spec Expr.copy id R xs`. A language-independent definition such as `Callback` takes the existing `[c : Local.Logic]`. A contract for a particular machine requests `[LogicFor w]`. The caller supplies no list of assumptions or compatibility proof.

The [display regression](../Tests/Modularity/Uniform.lean) checks the actual proof state with the local instance, including a non-default mask.

```text
□Hf : { P } e @ E { P }
∗HP : P
⊢ WP e @ E { P }
```

## The combined experiment

Read [Client](../Examples/Directory/Client.lean) before [Registry](../Examples/Directory/Registry.lean) or [Link](../Examples/Directory/Link.lean). The client cannot import the traversal implementation, the concrete Vault resource or the layout. A transitive import check enforces this separation.

1. Starting at `emp`, the linker uses `imod` to allocate an exclusive ticket and to publish the assertion `own g (view 1)` at a fresh key `k`. Its name can be shared. The underlying fragment remains linear.
2. Inside the recursive body, the issuer places a receipt and the boxed callback contract into `inv ns (saved k P ∗ □ X)`. The storage rule infers both parts. The proof never asks for a code for the callback.
3. **Hide the input.** The package existentially binds the supplier's predicate `Q`. The consumer has a permit for `P`. It has no way to assume `Q = P`. The registry opens the exact installed code with `Store.access`, copies the persistent receipt, decodes the callback and restores the row and mask before dispatch.
4. **Dispatch.** From `names k Q ∗ names k P` the directory proves `⌜Q = P⌝`. The consumer rewrites the input and uses the ordinary map law with the real ticket. Both storage operations use same-mask updates under the current WP.
5. **Close.** The physical entry step and `Canon.recursive` discharge the recursive assumption. The linker supplies the traversal proof, initial Vault resource and state interpretation. Ordinary adequacy yields the following [theorem](../Examples/Directory/Link.lean).

```text
linked (t : Tree) : (lang traverse).Safe (.copy t) () (fun y => y = t)
```

For every input tree, every reachable non-value can step, and any returned result equals the input. This is a safety theorem. It supplies no termination bound. The directory is a logical protocol with a real shared invariant. The traversal machine is sequential and has no physical registry instruction. The [concurrent slot](Once.md) shares a named task across a physical fork and handles callback reentry.

[Integration tests](../Tests/Modularity/Integration.lean) follow constants in proof bodies. The integration theorem must use allocation, agreement, both invariant operations, the public map implementation, recursive soundness and physical adequacy.

## Selecting a named resource

A role selects a resource kind. A name chooses a fresh index within it. The [memory library](../Noel/Ghost/Heap.lean) takes `[InG s Role (Heap.Resource L V)]` and a `γ : Name Role`. Its rules range over all matching layouts. Only linkers specify where each bank lives.

```lean
abbrev layout : Model where
  layout := bank HeapRole (Heap.Resource Nat Val) ⊕ᵍ bank Once.Store.Key (Saved Unit)
```

The [linked program](../Examples/HeapLang/Linked.lean) uses one bank for heap addresses and a second for names of semantic assertions. The [directory roles](../Examples/Directory/Roles.lean) show how two banks of the same algebra can use the same numeric index independently. Use one distinct role per independent bank. An ordinary `M` with `RA M` has zero assertion arguments. The declaration `bank R M` already includes its storage operation.

The role determines the declaration. Typeclass search looks in the right branch first. Prepending a bank to a layout preserves existing selections, even in a proof generic in the old layout. Two occurrences of the same role do not create two independently selectable banks. Give them distinct roles. [The lookup tests](../Tests/Ownership.lean) check this order and a local choice of the other path. Using the payload type as a second input to search made the operation ambiguous in generic `own γ x` expressions.

The [bank](../Noel/Ghost/Bank.lean) records absence separately from a present unit. A fragment never disappears from the support of a product. An implementation that equates absence with the algebraic unit would fail for cancellative examples, as [the counterexample](../Examples/Directory/Roles.lean) shows. Bounded support on valid frames proves freshness for `own_alloc_from`. The common `own_alloc` rule hides the numeric lower bound.

The product path is internal. [`InG.sub`](../Noel/Ghost/Signature.lean) composes the embeddings at that path. [`SubG`](../Noel/Ghost/Transport.lean) also has an independent mathematical role. Its left adjoint maps ownership and transports updates in the presence of frames. This is why ordinary authors supply only membership, while algebra authors can work with embeddings directly.

## Extensible ownership of formulas

A [signature](../Noel/Ghost/Signature.lean) declares operations, their argument positions, an algebra parameterized by the code type and the resource emitted for an operation. The type of positions is chosen independently of that code type. This separates positivity of the one grammar from variance of the resource. The [edge library](../Examples/Directory/Transition.lean) illustrates the whole declaration.

```lean
abbrev Edges : Signature where
  Op := Unit
  Arg _ := Bool
  Val D := Agreement (D × D)
  alg _ := inferInstance
  emit _ atEnd := Agreement.single (atEnd false, atEnd true)
```

The library defines `edge k src dst` by supplying a Boolean-indexed family of semantic assertions to `own`.

```lean
abbrev edge (k : Name Key) (src dst : iProp s) : iProp s :=
  own k () (fun b : Bool => if b then dst else src)
```

Its theorem recovers equality of both endpoints with `own_agree`. `InG.read` ensures that the interpreted operation owns exactly the resource selected for that role. Using two separate selection mechanisms would require a further coherence premise at every assembly.

Most libraries can use `saved` and `savedPred` directly. A [collection](../Examples/Directory/Catalog.lean) can name a family of other receipts.

```lean
abbrev collection {s : Signature}
    [InG s Entry (Saved Unit)] [InG s FamilyKey (Saved Nat)]
    (g : Name FamilyKey) (k : Name Entry) (P : Nat → iProp s) : iProp s :=
  savedPred g fun i => saved k (P i)
```

[The second assembly](../Tests/Modularity/Reorder.lean) moves banks, changes the parenthesization of the product and inserts an independent edge operation. The same `publish` proof works in both layouts. The extended one installs an invariant about an edge with a single receipt at one endpoint and a collection at the other. The proof checks that the *assertions* can be represented. Obtaining a particular inner receipt still requires the publication rule for its payload.

A [counter with an assertion parameter](../Tests/Ownership.lean) checks an update that depends on sharing. Its operation owns the full counter at `i` together with agreement on `P`. The allocation law `own_alloc_with` asks for validity under every choice of payloads. The update law `own_update_with` instantiates both sides with the **same** encoding. Replacing `i` by `j` preserves agreement even under an unknown frame. Quantifying over two independent encodings would lose this fact. The old ownership supplies the representability of `P`, so `advance` needs no storage assumption. First-order `own_alloc` and `own_update` specialize these rules to the empty family.

### Choosing what to expose

| Client action | Required information |
|---|---|
| Define an assertion, a triple or a predicate family | Its ordinary semantic arguments |
| Use ownership | A typed name and one `InG` for the role |
| Open an existing invariant | A handle and a mask containing its namespace |
| Install an invariant with body `P` | `P` and inferred `Storable P P` |
| Publish a fresh receipt for `P` | Inferred `Storable P` |
| Use a receipt obtained from another library | The [naming law](../Noel/Ghost/Naming.lean) suffices |
| Define a new kind of resource | One signature and its algebra laws |
| Change the invariant table implementation | A code type, an interpretation, table operations and their validity proofs |

[The design](Design.md#exactly-what-can-be-stored) proves the relationship between the two uses of `Storable`. Clients never supply a separate compiler, operation membership, payload interpreter or representation dictionary.

## Uniform partial correctness

Use ordinary Lean instance polymorphism. A generic predicate takes `[c : Logic]`. A library tied to a particular world needs only `[LogicFor w]`. The [indexed class](../Noel/Carol/Logic.lean) contains just that world’s pending assumptions. Keeping the class separate from the data means that passing an ordinary argument `(σ : Canon.Hypotheses w)` cannot change what an unrelated WP means. Neither view stores a second interpretation. Lean can recover the packed context from the indexed one and project the indexed context for the same world from a packed one.

| What you are writing | How Lean gets the environment |
|---|---|
| Several predicates and proofs | Declare `variable [LogicFor w]` in a [section](Carol.md#supplying-the-environment). Ordinary arguments can mention contracts before the colon. |
| A library theorem | Write `theorem run [LogicFor w] (e : L.Expr) …` if the section has no environment yet. Use ordinary proof tactics. |
| A named predicate such as [`ReturnsZero`](../Examples/HeapLang/Landin/Interface.lean) | Uses such as `ReturnsZero f` in a postcondition inherit the enclosing interpretation. |
| A library passed to a future caller | A field can bind `[LogicFor w]` directly. A proposition such as [`MapSpec`](../Examples/Map/Interface.lean) uses `∀ [LogicFor w], …` so the caller can choose a fresh context later. |
| A completed input inside an open theorem | Write `(closed w => WP e { P }) ⊢ WP e { P }`. Only the first occurrence of WP is fixed. |

**Where does generalization matter?** An ordinary premise `(h : CallbackSpec f)` takes the same instance as the result. A recursive caller may only have that callback in its current environment. Requiring the callback itself to work for *every* instance would make the theorem harder to apply. In contrast, the input to [`recursive_spec`](../Noel/Carol/Recursion.lean) must accept the environment of a group that the provider has yet to see. Lean passes the body theorem directly, and Canon instantiates it with that group.

There is no default closed instance. A fixed world participates in unification even when another world shares its language and carrier. When nothing else determines an abstract `w`, bind it as `(w : World L A)` so a caller can supply it. Use a single ambient environment for ordinary proofs. In a [multi-world comparison](Carol.md#comparing-two-worlds), a fixed-world call can use its unique matching instance. Select a local instance explicitly for unindexed syntax or two competing contexts at the same world. [Scope tests](../Tests/Modularity/Uniform.lean) cover named callbacks, shadowing, native class fields and conflicting choices. The [selection tests](../Tests/Modularity/Environment.lean) also pass whole polymorphic providers under a second instance of the same type. The expected type identifies the fresh parameter. [Storage tests](../Tests/Storage.lean) reject bare specifications and named calls with no environment. [Integration tests](../Tests/Modularity/Integration.lean) inspect the implicit parameters, completed conclusions and proof dependencies.

A completed conclusion lifts to the current proof, while the same move on an input would require converting an unchecked callback into a completed one. The distinction is visible at the boundary where `Canon.recursive` supplies the recursive hypotheses and discharges them after checking progress.

| Operation | Direction available |
|---|---|
| Return, pure step, cut, evaluation context, postcondition wand | [Hypotheses](../Noel/Canon/Hypotheses.lean) proves each rule once using the empty closure theorem. |
| Framing and same-mask update | `frame` derives from the continuation wand. `absorb` uses the update layer. `imod` works directly, including under pending assumptions. |
| One-step introduction | For the open judgment `J` and `F = stepWP w`, `introduce` proves `F J ≤ J`. |
| Import a completed judgment | `Hypotheses.known` gives `wp ≤ J`. A completed atomic operation can be imported this way. |
| Export or unfold under arbitrary assumptions | [Two counterexamples](../Tests/Modularity/Uniform.lean) rule out `J ≤ wp` and `J ≤ F J` uniformly. |
| Total correctness | `TWP` retains its least fixed point. Total recursive clients need a well-founded decrease. |

The counterexample seeds a local query for `ret 0` with precondition `emp` and postcondition `False`. Such a seed is available as a local assumption. Export would give ordinary WP for a false postcondition on a value. Adequacy on the zero-step run contradicts that postcondition. Unrestricted unfolding would imply export by coinduction. The counterexample pinpoints why a common interface containing a two-way unfolding law is unsound.

This separation of client syntax from interpretation follows the motivation of [MoSeL](https://iris-project.org/pdfs/2018-icfp-mosel-final.pdf). The specific WP rules and their limits above are results about Noel. They require no new proof-mode implementation.

## When a new recursive rule is safe

First try deriving the rule from the existing uniform operations. This suffices for `frame`. If the least closure needs a new generating rule, use the following sufficient test from [Criterion](../Noel/Canon/Compatibility.lean). Write `≤` for pointwise entailment, `∧` for additive conjunction and `∨` for pointwise disjunction. Let `F` be the one-step program operator and `K` a candidate closure operator.

```text
Compatible F K
  K is monotone
  for every C,  K C ≤ C  implies  K (C ∧ F C) ≤ F C

C = μ X. S ∨ K X
S ≤ F C  implies  C ≤ ν F
```

The second premise says that the rule can advance its conclusion when each recursive premise can already advance and the current approximation is closed under that rule. To see sufficiency, put `D = C ∧ F C`. The seed is below `D` by inclusion and the progress premise. For `K D`, monotonicity and closure give `C` while compatibility gives `F C`. Least-fixed-point induction yields `C ≤ D`. Project the right conjunct and apply coinduction.

`Compatible.merge` combines independently justified rules by pointwise disjunction. Closure under the union implies closure under each summand. `checkedClosure` reconstructs the existing Canon closure from completed WP, same-mask update, bind and the physical step, with exactly the existing progress premise. `Canon.sound` uses this combined certificate directly. If two proposed rules need each other's closure assumptions, verify the package as one operator. Failure of this sufficient test alone proves no impossibility result.

## Integration checks

[Proof dependency tests](../Tests/Modularity/Integration.lean) trace the new ownership rules through the counter and the lock. They also check the recursive entry rules used by the map, lock and counter, invariant access in Landin's knot, and the path from the directory client to adequacy. See [the library guide](Modularity.md) for the four client interfaces.

The [second layout](../Tests/Modularity/Reorder.lean) checks publication and installation independently. The full traversal client uses the first layout. The [concurrent slot](Once.md) reuses the directory's [naming protocol](../Noel/Ghost/Naming.lean) with its own signature and validates two consumers on a real machine word.

Routine work includes derived lemmas, library assembly and proof-mode improvements. Research remains in characterizing which semantic protocols have a positive presentation, which additional recursive rules preserve progress, and what stronger storage semantics would retain the same public interface. Expressive equivalence with Iris would require separate evidence.

## Reproduce the checks

```sh
lake build
lake test
```

The [dependency tests](../Tests/Boundary.lean) check the imports and proof dependencies. The [positivity test](../Tests/Positivity.lean) checks the expected kernel rejection inside a temporary Lean environment. For individual results, use `#print axioms Noel.Registry.Catalog.linked` after `import Examples.Directory.Link`.
