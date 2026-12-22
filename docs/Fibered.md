# Fiber as a mathematical toolkit

Consider a callback whose input is `x` and whose result is `v`. Its caller owns a resource `R x` that the callback should leave untouched. When the callback returns, the proof can use both `Φ x v` and the original `R x`. The frame can depend on the input. It cannot be chosen retroactively after learning `v`.

The user writes an ordinary Lean function and calls `iframe`, as in [the callback proof](../Examples/Twice.lean). The distinction between input and result gives a useful check on the type of the frame. The program rules themselves can be proved at a single input.

[Fiber and modular libraries](FiberAndLibraries.md) tests what survives changes of ghost resources, operation signatures and recursive assumptions.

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
| Masked update | `Fiber.masked` at varying endpoints | `masked_subst`, `masked_frame`, `world_subst` |
| Indexed recursion | `FP.solve` in the fiber over `Γ × I` | `over_subst` and `over_at` |
| Program with free parameters | `Frame.inContext` applied to either WP | `lift_value`, `lift_subst`, `lift_frame`, `lift_bind` |

The [implementation](../Noel/Core/Fiber.lean) places pointwise instances under a scope. A function in a client's Lean environment does not become a BI model merely because the client imports Noel. The abstract fixed-point arguments in [Core/FixedPoint](../Noel/Core/FixedPoint.lean) only use a complete order until they need to transport a resource.

Noel does not formalize the equivalence of 2-categories in Theorem 4.15, arbitrary changes of base, a general theory of strong monad liftings, credits or local independent products. We make no assumption that a language's syntax with nondeterminism and fork forms the computational monad of §5. The operational counterparts for return, bind and framing have separate proofs for the small-step interface.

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

[The program theorem](../Noel/Program/Lifting.lean) specializes this statement to `W x = wp w (mask x) (expr x)`. The type of `R` forbids dependence on a future return. Physical state changes still require program steps and update laws. Reindexing alone cannot allocate a name or open an invariant.

## Indexed updates

[The update on a single assertion](../Noel/Core/Update.lean) is `worldShift pool E F P = pool E -∗ update (pool F ∗ P)`. It needs only a BI with basic updates. [The store](../Noel/Vault/Update.lean) supplies its pool, then proves the two laws specific to masks. [The indexed operation](../Noel/Core/Mask.lean) applies the resulting dictionary at each input.

```text
masked E F P x = shift (E x) (F x) (P x)
f* (masked E F P) = masked (E ∘ f) (F ∘ f) (f* P)
masked E F (masked F G P) ≤ masked E G P
masked E F P ∗ R ≤ masked E F (P ∗ R)
```

A constant mask pair would lose information when a Boolean selects between the empty and full masks. [The test](../Tests/Updates.lean) swaps those branches, checks that their masks differ, composes updates with a spatial frame and checks mask restoration. It also relates two calculations. Lifting the concrete store update gives the same result as applying `worldShift` in the family BI with pool `m ↦ pull m pool`. This equality reduces by definition. There is one set of update laws for an implementer to supply.

## Indexed fixed points

The abstract [BI interface](../Noel/Core/BI/Base.lean) has no dependency on resource semantics. The [resource instance](../Noel/Core/BI.lean) and the family construction both implement that interface. Joins and meets in the fiber over the recursive indices now define [both fixed points](../Noel/Core/FixedPoint.lean).

Write `f : Δ → Γ` for a substitution. `existsAlong f` takes the direct image of a predicate using the graph of `f`, equality and existential projection. `forallAlong f` takes a meet over the preimages. Their adjunctions give `∃f ⊣ f* ⊣ ∀f`. Here `f*` denotes `pull f`.

For monotone operators `F` over Γ and `G` over Δ, require the square `f* (F X) = G (f* X)` for every candidate `X`. Then substitution commutes with both extrema. Pulling back a post-fixed point yields one inequality for the greatest solution. For the converse the unit of `∃f ⊣ f*` makes `∃f (ν G)` post-fixed for `F`. The least solution uses the counit of `f* ⊣ ∀f`. This proof needs neither invertibility nor a continuity premise.

In `FP.over` a parameter `γ` selects an equation over a complete query type `I`. The global operator acts in the fiber over `Γ × I` and can inspect all recursive queries at the current parameter. Substitution acts by `f × id` and satisfies the square by construction. `FP.over_at` recovers one equation from the global fixed point.

[The regression experiment](../Tests/Indexed.lean) covers duplication, the empty context and failure when an edge is lost. The Boolean query `true` steps to `false`, whose result is a constant. Projecting to `true` and replacing that edge by a self-loop changes the greatest solution when the constant is false and the least solution when it is true. Monotonicity of both systems cannot repair a missing commuting square.

## WP lifting

The internal query type is `mask × expression × postcondition`. Recursive calls on this type can change every coordinate. For instance a child thread starts at full mask with the world's fork postcondition. The [step operator](../Noel/Program/Step.lean) quantifies over physical transitions directly. [WP and TWP](../Noel/Program/WP.lean) evaluate its greatest and least fixed points on one query. The [scalar rules](../Noel/Program/Rules.lean) prove both bind simulations, using a certificate that the selected context reflects and preserves steps.

An **external parameter** `x : Γ` can select a different world, mask and expression. Once a computation starts, its parameter stays fixed. [Frame.inContext](../Noel/Core/Frame.lean) suffices for the derived [program lifting](../Noel/Program/Lifting.lean). For either choice of `W = wp` or `W = twp`, define

```text
lift W w E e Φ x = W (w x) (E x) (e x) (fun v => Φ (x,v))
f* (lift W w E e Φ) = lift W (w ∘ f) (E ∘ f) (e ∘ f) ((f × id)* Φ)
lift W w E e Φ ∗ R ≤ lift W w E e (Φ ∗ π* R)
```

[The comparison theorem](../Tests/Modularity/Fiber.lean) shows that solving a global equation over `Γ × Query` would give the same result. That construction also requires a commutation proof to recover a single input. The definition above gives substitution by reduction and bind by applying the scalar rule at `x`. [Dependency checks](../Tests/Boundary.lean) enforce the direction of reuse.

[The experiment](../Tests/Lifting.lean) swaps two inputs, varying the world, mask, expression, evaluation context and postcondition. Both solutions select the expected mask and result on return. An input-dependent frame is valid. A postcondition that chooses two distinct resources based on a future Boolean result cannot be such a frame.

## Why the frame construction matters

At fixed computation, let `W : (B → A) → A` and compare transformers by pointwise entailment. Define

```text
Strong W    := ∀ Φ R, W Φ ∗ R ⊢ W (fun v => Φ v ∗ R)
core W Φ    := ∀ R, R -∗ W (fun v => Φ v ∗ R)
```

Selecting `emp` gives `core W ≤ W`. To frame `core W` by `R` and then test another frame `S`, test `W` once with `R ∗ S`. Associativity supplies the required rearrangement. If `V` is strong, then `V ≤ W` exactly when `V ≤ core W`. This gives the largest frame-preserving refinement, the identity law for strong transformers and idempotence. This specialization works without a bind law.

A [one-cell counterexample](../Tests/Fiber.lean) adapts Example 5.14 of the paper. `wipe` evaluates a postcondition at the resource unit for every input. It accepts `emp`. Framing that specification with an exclusive cell view would imply that the view holds at the unit. A case split on the possible frame proves this impossible. Lean therefore proves `core wipe ≠ wipe`.

For both of Noel's fixed points the opposite conclusion holds. The [one-step proof](Design.md#one-framing-argument-for-both-fixed-points) preserves a linear resource through mask changes while giving it only to the main residual. Existential image and right residual lift this fact to the two fixed points. As a result `wp_frame_core` and `twp_frame_core` prove the frame quantifier redundant. No client has to introduce or eliminate it.

The generic results, the application to Noel's WP and the counterexample are [audited](../scripts/Audit.lean) independently of the program examples. The [proof ledger](ProofStatus.md) also covers bind, recursion, the concrete provider and physical adequacy.
