# Modular libraries for Noel

**Decision.** Add named resource components, a strictly positive language for describing operations on stored formulas, and a lexical binder for higher-order library proofs. Keep the open WP, the existing Vault table and Carol's contract syntax. A library asks for the capabilities it uses. The application selects the resource layout and the concrete store.

The starting point is [the completed adequacy proof](https://github.com/Wybxc/Noel/commit/cdff41d9fc177de6f8248ec80ea400c398a8bd0f). The [proof ledger](ProofStatus.md) covers the default targets. The new interfaces live in the optional [Studies](../Studies.lean) target so that a program importing `Noel` acquires no new instances or notation. The only change to the core is public visibility for two existing [bind lemmas](../Noel/Canon/Soundness.lean).

| Question | Decision | Test that can refute the design |
|---|---|---|
| Can two libraries independently ask for the same algebra? | A role selects a bank of names. The linker supplies the projection and embedding. | Two exclusive fragments at the same index must coexist across banks and conflict within one bank. |
| Can an extension describe ownership of its own kind of stored data? | Recurse over an operation's arguments. Choose its backing algebra after the descriptor type exists. | Publish a family of descriptors containing another extension's operations, then install the family receipt in an invariant. |
| Can a library accept a callback whose proof is in progress? | Bind the interpretation once around the entire law. Use the same interpretation for the callback and result. | Apply a separately compiled traversal and a higher-order lock inside an arbitrary stage. Reject unconditional export. |
| Can these choices coexist? | Keep a name, a reusable callback contract and the caller's actual resource distinct. | Derive a physical result from an empty client context, with no assumed traversal, receipt or callback law. |

## Start with the client

The running program satisfies the equation `copy(t) = map(copy, children(t))`, where `map` returns a tree node. The machine takes one physical step from `copy` into its body. At this point the recursive callback is available locally. The implementation of `map` only recurses on the list spine.

The [provider's contract](../Studies/Modularity/Map.lean) is the following excerpt.

```lean
abbrev MapLaw (m : MapOp) (w : World (lang m) A) : Prop :=
  uniform w => ∀ (f : Tree → Expr) (g : Tree → Tree) (R : A) (xs : List Tree),
    Callback f g R ∗ R ⊢ WP (m f xs) { t => ⌜t = Tree.node (xs.map g)⌝ ∗ R }
```

`Callback f g R` means `□ ∀ x, { R } (f x) { y => ⌜y = g x⌝ ∗ R }`. The box allows reuse of the contract. Each call consumes and returns its own `R`. In the [provider](../Studies/Modularity/Provider.lean), `wp_library` introduces the local interpretation. The two calls are ordinary Carol commands.

```lean
    wp_apply Hf using [HR] as y ⟨%hy, HR⟩
    wp_apply ih using [HR] as ys ⟨%hys, HR⟩
```

The [recursive caller](../Studies/Modularity/Map.lean) writes `have call := law Expr.copy id R xs`. The outer library declaration binds `w` once. No stage or proof of compatibility is passed at the call site. For a language-independent definition such as `Callback` the existing `[c : Local.Logic]` is sufficient. For a particular machine `uniform w =>` fixes the world while leaving its proof stage implicit.

The [display regression](../Studies/Modularity/Limits.lean) checks the actual proof state under the new binder, including a non-default mask.

```text
□Hf : { P } e @ E { P }
∗HP : P
⊢ WP e @ E { P }
```

## The combined experiment

Read [Client](../Studies/Modularity/Client.lean) before [Registry](../Studies/Modularity/Registry.lean) or [Link](../Studies/Modularity/Link.lean). The client cannot import the traversal implementation, the concrete Vault resource or the layout. A transitive import check enforces this separation.

1. **Allocate.** Starting at `emp`, the linker allocates an exclusive ticket `g`. It publishes the descriptor `ticket g` at a fresh directory key `k`. Write `P` for ownership of the ticket. A permit is `□ names k P ∗ P`. Agreement about the meaning of a name gives no right to spend the ticket.
2. **Register the pending callback.** Inside the recursive body, the issuer stores a receipt and a representation of the boxed callback contract. The concrete registry uses `Store.install` with an actual Vault row. The row contains ownership of the receipt and the chosen payload code. For this boxed contract `packBox` chooses truth and retains the semantic contract in the persistent converter attached to the handle. The raw recursive WP never becomes a formula constructor.
3. **Hide the input.** The package existentially binds the supplier's predicate `Q`. The consumer has a permit for `P`. It has no way to assume `Q = P`. The registry opens the exact installed code with `Store.access`, copies the persistent receipt, decodes the callback and restores the row and mask before dispatch.
4. **Dispatch.** From `names k Q ∗ names k P` the directory proves `⌜Q = P⌝`. The consumer rewrites the input and uses the ordinary map law with the real ticket. Both storage operations use same-mask updates under the current WP.
5. **Close.** The physical entry step and `Canon.recursive` discharge the recursive assumption. The linker supplies the traversal proof, initial Vault resource and state interpretation. Ordinary adequacy yields the following [theorem](../Studies/Modularity/Link.lean).

```text
closed (t : Tree) : (lang traverse).Safe (.copy t) () (fun y => y = t)
```

For every input tree, every reachable non-value can step, and any returned result equals the input. This is a safety theorem. It supplies no termination bound. The directory is a logical protocol with a real shared invariant. The traversal machine is sequential and has no physical registry instruction. The [lock study](../Studies/Modularity/Lock.lean) exercises a separate concurrent interface. A forked registry client remains a useful next test.

[Studies.lean](../Studies.lean) follows constants in the proof bodies. The integration theorem must depend on allocation, agreement, both invariant operations, the new map proof, the recursive soundness theorem and physical adequacy. A direct appeal to the old traversal theorem would fail this check. These checks detect accidental bypasses. They cannot establish that every possible proof needs the same protocol.

## Named first-order ownership

[Bank](../Studies/Modularity/Bank.lean) implements finite products of banks. A bank maps natural names to optional payloads. Validity supplies a bound beyond which all entries are absent and requires valid payloads at each occupied index. The carrier admits invalid elements so that composition is total.

A missing entry and `some unit` differ. A product of occupied entries stays occupied even when the payloads cancel. This distinction matters when finite support is imposed as a validity condition on a total function space. For pointwise XOR, two everywhere-true functions yield an everywhere-false function. Defining support by nonzero values would violate downward closure of validity. [The cancellation example](../Studies/Modularity/Roles.lean) checks this case.

A library asks for `[InG U Role M]`. The role is part of `Name Role` and allows two clients of `Cell.Memory` to use the same numeric index. `SubG X U` supplies `put`, `get`, a retraction, preservation of unit, composition and core, projection of validity and the following law for every surrounding frame `f`.

```text
valid (put x · f)  ↔  valid f ∧ valid (x · get f)
```

This law is what lets a local update survive an unknown global frame. `thenInto` composes such embeddings. The outermost embedding changes only `Vault.Res.user`. [Ownership](../Studies/Modularity/Ownership.lean) proves the following rules with the existing basic update.

| Rule | What a library gets |
|---|---|
| `own_op` | Split or join two fragments at the same typed name. |
| `own_valid` | Extract validity of the local payload. |
| `own_persist` | Box ownership when the core equals the payload. |
| `own_update` | Lift a change valid against every compatible local frame. |
| `own_alloc` | Allocate a valid payload above a requested lower bound, fresh against the current frame. |

Freshness here concerns the allocated bank at this update. Permanent non-reuse requires keeping a reservation. Roles prevent accidentally passing a ticket name where a counter name is expected. A linker can still deliberately route both roles to the same bank. Where separation matters, check the actual projections as in `sameIndex`. Provide one scoped route per requirement at assembly and keep product search out of library code.

The names are inspired by [Iris ownership](https://plv.mpi-sws.org/coqdoc/iris/iris.base_logic.lib.own.html), where `inG` expresses membership of a CMRA and `subG` compares functor signatures. Noel's `SubG` here is an explicit embedding of discrete resource algebras. The prototype checks counter updates and ticket exclusion independently of `Shared.Slot`. The existing complete [CAS](../Examples/Counter.lean) and [lock](../Examples/Shared/SpinLock.lean) examples still use that layout.

## Extensible ownership of formulas

Use a positive signature for the **arguments of an operation**. Leave its resource algebra out of the recursive datatype. The order of construction in [Presentation](../Studies/Modularity/Presentation.lean) is fixed.

```text
B                         product of first-order banks
s = (Symbol, Arg)         operation symbols and their argument positions
D = Desc B s              well-founded syntax, including atom a (Arg a → D)
U                         B plus banks chosen using the completed type D
compile : D → Vault.Formula U
meaning d = (vault U).denote (compile d)
```

`Arg a` is determined before `D` exists. The language includes ordinary BI syntax, names, saved families and the extension node. Signature sums combine independent publishers. Ordinary constructors compile recursively. An extension node compiles to `.own (emit a args)`, where the emitter gets the **raw descriptors** of its arguments. Each extension proves the interpretation equations and update laws it advertises. The type of an emitter alone ensures none of these laws.

[Catalog](../Studies/Modularity/Catalog.lean) uses one operation with a single argument and another with a natural-number family. The backing agreement algebra is a graph `D → Prop` with union and at most one valid proposal. The parameter occurs negatively. The [isolated rejection test](../scripts/StudyNegative.lean) checks that Lean rejects the direct recursive constructor `own : Agreement Direct → Direct`. The staged construction accepts that same algebra once `D` exists.

Three computation rules are definitional equalities.

```text
meaning (ticket g)     = own g (view 1)
meaning (note k d)     = receipt k d
meaning (book h ds)    = row h ds
```

`Catalog.install` puts `row h (fun i => note k (payload i))` into a real invariant. A family receipt identifies the published family. It confers no ownership of the notes it describes. This example exercises nesting. The integrated registry uses the single-entry operation.

**Changing the assembly.** [Signature](../Studies/Modularity/Signature.lean) makes the position of a symbol an `InSig` requirement. A path through a sum selects the original argument type. `readInject` proves that syntax and interpretation use the same path. The independently defined [transition operation](../Studies/Modularity/Transition.lean) uses a Boolean position for two endpoint descriptions and backs them with agreement on a pair. It asserts agreement about the endpoints only. It gives no transition permission.

[Reorder](../Studies/Modularity/Reorder.lean) compiles one `collection` definition twice. The original signature is `one + many`. The new signature is `(many + transition) + one`, with the base resource moved from the left of the product to the right. Both interpretations yield the expected family ownership. A new invariant then stores a transition receipt mentioning both older operations. The descriptor compiler and Vault stay unchanged. This checks reuse of the source definition under a new assembly. It supplies no conversion of live handles between already running stores.

**What the representation buys.** The compiler goes in one direction. Several descriptors may have equal meanings, as proved by `differentSyntax`. The issuer retains the chosen descriptor. Agreement at one key yields descriptor equality, hence equality of meanings. Equality of meanings alone cannot change the stored identity. `Rep` still names a fixed code. `Storable` can choose a code at registration with a reusable two-way conversion. Neither operation quotes arbitrary semantic assertions.

**Boundary.** A recursive argument such as `(D → Prop) → D` cannot simply be inserted among the allowed arguments. A protocol must present its data through positions fixed before `D` exists. This design covers the tested agreement protocols. Expressiveness for an arbitrary resource over the final assertion type, semantic identification of equivalent codes, and replacing Vault's authority and mask discipline are all separate questions. Keep the existing invariant and saved-predicate machinery until a replacement can reproduce their laws.

For a [HOL port](HOL.md), fix the finite sum of symbols at assembly and represent the argument positions by a common index type and a domain predicate. The proof obligations are well-foundedness of the descriptor trees, respect for the chosen representation of unused positions and the emitter equations. The Lean experiment supplies no HOL theorem about this translation.

## Uniform partial correctness

[Ambient](../Studies/Modularity/Ambient.lean) binds `Ambient w` and locally selects `Local.ofStage` for the entire proposition. The proof opens the same context with `wp_library`. A closed caller selects `inWorld w` once. The recursive boundary selects the stage supplied by `Canon.recursive`. The binder takes precedence over an existing logic for another world with the same carrier. The shadowing test checks both the intended definitional equality and rejection of the wrong one.

The uniformity requirement belongs at the library boundary. A global default could silently select completed WP in a recursive proof. A law about one already completed callback cannot be made uniform by applying a coercion to its conclusion. [The lock study](../Studies/Modularity/Lock.lean) calls the completed acquire and release rules on either side of a callback at the current stage. It uses the same surface syntax for all three calls.

| Operation | Direction available |
|---|---|
| Return, pure step, cut, evaluation context, postcondition wand | [Stage](../Noel/Canon/Stage.lean) already proves them for both interpretations. |
| Framing and same-mask update | `frame` derives from the staged wand. `absorb` uses the update layer. `iapply wp_update` exposes a goal for `imod`. |
| One-step introduction | For stage interpretation `J` and `F = stepWP w`, `introduce` proves `F J ≤ J`. |
| Import a completed judgment | `Stage.known` gives `wp ≤ J`. A completed atomic operation can be imported this way. |
| Export or unfold at an arbitrary stage | [Two counterexamples](../Studies/Modularity/Limits.lean) rule out `J ≤ wp` and `J ≤ F J` uniformly. |
| Total correctness | `TWP` retains its least fixed point. Total recursive clients need a well-founded decrease. |

The counterexample seeds a local query for `ret 0` with precondition `emp` and postcondition `False`. Such a seed is available as a local assumption. Export would give ordinary WP for a false postcondition on a value. Adequacy on the zero-step run contradicts that postcondition. Unrestricted unfolding would imply export by coinduction. The counterexample pinpoints why a common interface containing a two-way unfolding law is unsound.

This separation of client syntax from interpretation follows the motivation of [MoSeL](https://iris-project.org/pdfs/2018-icfp-mosel-final.pdf). The specific WP rules and their limits above are results about Noel. They require no new proof-mode implementation.

## When a new recursive rule is safe

First try deriving the rule from the existing uniform operations. This suffices for `frame`. If the least closure needs a new generating rule, use the following sufficient test from [Criterion](../Studies/Modularity/Criterion.lean). Write `≤` for pointwise entailment, `∧` for additive conjunction and `∨` for pointwise disjunction. Let `F` be the one-step program operator and `K` a candidate closure operator.

```text
Compatible F K
  K is monotone
  for every C,  K C ≤ C  implies  K (C ∧ F C) ≤ F C

C = μ X. S ∨ K X
S ≤ F C  implies  C ≤ ν F
```

The second premise says that the rule can advance its conclusion when each recursive premise can already advance and the current approximation is closed under that rule. To see sufficiency, put `D = C ∧ F C`. The seed is below `D` by inclusion and the progress premise. For `K D`, monotonicity and closure give `C` while compatibility gives `F C`. Least-fixed-point induction yields `C ≤ D`. Project the right conjunct and apply coinduction.

`Compatible.merge` combines independently justified rules by pointwise disjunction. Closure under the union implies closure under each summand. `checkedClosure` reconstructs the existing Canon closure from completed WP, same-mask update, bind and the physical step, with exactly the existing progress premise. The original `Canon.sound` remains the implementation used by programs. If two proposed rules need each other's closure assumptions, verify the package as one operator. Failure of this sufficient test alone proves no impossibility result.

## Promotion order

| Order | Work | Acceptance condition |
|---|---|---|
| 1 | Move the banks and ownership lemmas into a library above Vault. Migrate worker receipts and lock tickets first. | Existing client statements survive. Add a second instance of the same algebra without editing either library. Keep the physical word in the state interpretation. |
| 2 | Promote the lexical binder and uniform rules to Carol. Keep stage selection at entry checking and final linking. | Both map and lock providers use ordinary triples and `wp_apply`. Test masking, shadowing and failure of invalid export. |
| 3 | Promote the checked signature inclusion and emitter laws. Keep the compiler as the sole route into Vault. | Retain the third operation and both checked assemblies. Run the whole registry client under the second layout. |
| 4 | Give two forked clients the same registry handle with separately owned input resources. | Check the physical pool theorem. Reject a mismatched key, lost input or attempt to hold the invariant open across the callback. |

**Effort** includes auxiliary lemmas, instance generation for explicit layouts, code organization, migrations and tactic refinements for these decisions. **Research** remains in characterizing which semantic protocols have a positive presentation, which additional recursive rules preserve progress, and what stronger storage semantics would retain the same client interface. A general equivalence in expressive power with Iris would require separate evidence.

## Reproduce the checks

```sh
lake build
python3 scripts/check.py --strict
lake build Studies
lake env lean -DwarningAsError=true scripts/StudyNegative.lean
```

The first pair checks the existing project and its named checkpoints. The second pair runs the optional studies, their dependency and axiom checks, and the kernel rejection in an isolated process. The excerpts above come from the linked Lean files. Inspect `#print axioms Noel.Study.Catalog.closed` after `import Studies` to check the final theorem directly.
