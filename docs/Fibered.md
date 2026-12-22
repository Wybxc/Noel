# Fibered separation logic in Noel

Consider a callback whose input is `x` and whose result is `v`. Its caller owns a resource `R x` that the callback should leave untouched. When the callback returns, the proof can use both `Φ x v` and the original `R x`. The frame can depend on the input. It cannot be chosen retroactively after learning `v`.

This is the concrete problem that the indexed semantics solves. The [client](../Examples/Twice.lean) still uses an ordinary Lean function and `iframe`. A library author never supplies a category, a fibration or a proof that substitution is functorial.

## Which part of the theory is implemented?

Li, Doenges and Azevedo de Amorim describe bunched fibrations, their relation to BI hyperdoctrines, and program logic via liftings in [*Fibered Separation Logic*](https://arxiv.org/abs/2611.08685). Noel implements a particular higher-order family model over small Lean types. This is the function-space construction of §3 with the structure in Definitions 4.12–4.14. The program side uses the frame-preserving operation in §6.1 and proves its universal property in the pointwise refinement order.

| Mathematical object | Lean representation | Checked evidence |
|---|---|---|
| Base object and substitution | A small type `Γ` and a function `f : Δ → Γ` | Lean products, functions and the unit type |
| Fiber over `Γ` | `Fiber.Pred Γ A`, an abbreviation for `Γ → A` | `Fiber.complete` and `Fiber.bi` lift a complete BI pointwise |
| Order and substitution | `Below P Q` and `pull f P = P ∘ f` | `pull_id`, `pull_comp`, `pull_mono`, `pull_const` and `pull_binary` |
| Projection quantifiers | `existsF` and `forallF` over `Γ × B` | `exists_adj`, `forall_adj` and their base-change equalities |
| Equality | `equalF`, the left adjoint of pullback along duplication | `equal_adj` and `equal_bc` |
| Generic predicate | `id : A → A` | `classify` identifies its unique classifying map |
| Framing | `Frame.core` and `Frame.Strong` | `refines`, `strong`, `universal`, `fixed_iff` and `idempotent` |
| Open program | `Frame.inContext` applied to a varying mask and expression | `wp_subst` and `wp_contextual_frame` |

The [implementation](../Noel/Core/Fiber.lean) places pointwise instances under a scope. A function in a client's Lean environment does not become a BI model merely because the client imports Noel. The abstract fixed-point arguments in [Core/FixedPoint](../Noel/Core/FixedPoint.lean) only use a complete order until they need to transport a resource.

Noel does not formalize the equivalence of 2-categories in Theorem 4.15, arbitrary changes of base, a general theory of strong monad liftings, credits or local independent products. We make no assumption that a language's syntax with nondeterminism and fork forms the computational monad of §5. Our operational counterparts for return, bind and framing have distinct proof obligations. Bind is still pending.

## How substitution works

In the fiber over `Γ × B` an assertion can mention both the parameter and a bound variable. Write `π` for the first projection and `δ(x,b) = ((x,b),b)`. Pointwise entailment gives three adjunctions.

```text
existsF P ≤ Q      iff  P ≤ pull π Q
pull π P ≤ Q       iff  P ≤ forallF Q
equalF P ≤ Q       iff  P ≤ pull δ Q
```

The first two use arbitrary joins and meets over the second coordinate. The third takes a join indexed by proofs that the last two coordinates agree. In particular the construction does not require decidable equality on `B`. Substituting for `Γ` before or after any of these operations gives definitionally equal functions. These are the three Beck–Chevalley checks.

For a family of predicate transformers `W x` the contextual form applies `W x` to `fun v => Φ (x,v)`. Under `f : Δ → Γ` the postcondition is reindexed by `(y,v) ↦ (f y,v)`. The value binder remains untouched. For a frame `R : Γ → A`, the postcondition uses `pull π R`.

```text
inContext W Φ ∗ R ≤ inContext W (Φ ∗ pull π R)
```

[The program theorem](../Noel/Program/Rules.lean) specializes this statement to `W x = wp w (mask x) (expr x)`. The type of `R` forbids dependence on a future return. Physical state changes still require program steps and update laws. Reindexing alone cannot allocate a name or open an invariant.

## Indexed updates

[Core/Update](../Noel/Core/Update.lean) takes a world-index type `M` and an assertion type `A`. The endpoints `E F : Γ → M` may vary independently. The update `U.run E F` maps predicates in the current fiber to predicates in that same fiber. Reindexing acts simultaneously on both masks, the updated assertion and its frame.

```text
f* (U.run E F P) = U.run (E ∘ f) (F ∘ f) (f* P)
U.run E F (U.run F G P) ≤ U.run E G P
U.run E F P ∗ R ≤ U.run E F (P ∗ R)
```

A constant mask pair per context would lose information as soon as a Boolean argument selects between the empty and full mask. [The test](../Tests/Updates.lean) swaps those branches, checks the masks differ, and checks restoration after the change of parameter. Substitution along each point `Unit → Γ` proves that every natural update is determined by its closed action. A model implementing the usual `MaskedUpdate A` therefore needs no additional typeclass instance.

The [Vault implementation](../Noel/Vault/Update.lean) constructs the action in the entire fiber first. For a family of pools `pool : M → A` its formula is `E* pool -∗ update (F* pool ∗ P)`. The inner update is the pointwise basic update. The closed action defines `Store.shift`. `Store.indexed_eq` proves that lifting the closed dictionary recovers the original indexed operation. Reservation and extension are the only mask-specific proofs, both using the enabled-token split. This separates the generic update reasoning from the concrete obligations for constructing the pool.

## Indexed fixed points

The abstract [BI interface](../Noel/Core/BI/Base.lean) has no dependency on resource semantics. The [resource instance](../Noel/Core/BI.lean) and the family construction both implement that interface. Joins and meets in the fiber over the recursive indices now define [both fixed points](../Noel/Core/FixedPoint.lean).

Write `f : Δ → Γ` for a substitution. `existsAlong f` takes the direct image of a predicate using the graph of `f`, equality and existential projection. `forallAlong f` takes a meet over the preimages. Their adjunctions give `∃f ⊣ f* ⊣ ∀f`. Here `f*` denotes `pull f`.

For monotone operators `F` over Γ and `G` over Δ, require the square `f* (F X) = G (f* X)` for every candidate `X`. Then substitution commutes with both extrema. Pulling back a post-fixed point yields one inequality for the greatest solution. For the converse the unit of `∃f ⊣ f*` makes `∃f (ν G)` post-fixed for `F`. The least solution uses the counit of `f* ⊣ ∀f`. This proof needs neither invertibility nor a continuity premise.

In `FP.over` a parameter `γ` selects an equation over a complete query type `I`. The global operator acts in the fiber over `Γ × I` and can inspect all recursive queries at the current parameter. Substitution acts by `f × id` and satisfies the square by construction. `FP.over_at` recovers one equation from the global fixed point.

[The regression experiment](../Tests/Indexed.lean) covers duplication, the empty context and failure when an edge is lost. The Boolean query `true` steps to `false`, whose result is a constant. Projecting to `true` and replacing that edge by a self-loop changes the greatest solution when the constant is false and the least solution when it is true. Monotonicity of both systems cannot repair a missing commuting square.

## Why the frame construction matters

At fixed computation, let `W : (B → A) → A` and compare transformers by pointwise entailment. Define

```text
Strong W    := ∀ Φ R, W Φ ∗ R ⊢ W (fun v => Φ v ∗ R)
core W Φ    := ∀ R, R -∗ W (fun v => Φ v ∗ R)
```

Selecting `emp` gives `core W ≤ W`. To frame `core W` by `R` and then test another frame `S`, test `W` once with `R ∗ S`. Associativity supplies the required rearrangement. If `V` is strong, then `V ≤ W` exactly when `V ≤ core W`. This gives the largest frame-preserving refinement, the identity law for strong transformers and idempotence. This specialization works without a bind law.

A [one-cell counterexample](../Tests/Fiber.lean) adapts Example 5.14 of the paper. `wipe` evaluates a postcondition at the resource unit for every input. It accepts `emp`. Framing that specification with an exclusive cell view would imply that the view holds at the unit. A case split on the possible frame proves this impossible. Lean therefore proves `core wipe ≠ wipe`.

For both of Noel's fixed points the opposite conclusion holds. The [one-step proof](Design.md#one-framing-argument-for-both-fixed-points) preserves a linear resource through mask changes while giving it only to the main residual. Existential image and right residual lift this fact to the two fixed points. As a result `wp_frame_core` and `twp_frame_core` prove the frame quantifier redundant. No client has to introduce or eliminate it.

The generic results, the application to Noel's own WP, and the counterexample are [audited](../scripts/Audit.lean) independently of the pending provider, bind, recursion and adequacy proofs. The [proof ledger](ProofStatus.md) records how far the end-to-end verification currently goes.
