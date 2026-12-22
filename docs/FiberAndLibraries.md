# What Fiber buys modular libraries

Use [Fiber](Fibered.md) where a change of parameters needs a law. Library authors use typed names, ordinary Lean parameters and [`library w => …`](Carol.md#supplying-the-environment) around the specification. Does a proposed indexed interface state a preservation law, remove a repeated proof or rule out a plausible mistake?

## Results

| Change | Mathematical payoff | Proof payoff in this implementation | Interface decision |
|---|---|---|---|
| Ordinary inputs Γ | Pointwise complete BI and substitution. Most naturality equations reduce by definition. | One linear postcondition rule accounts for a frame depending on the input. | Use Lean functions and implicit arguments. |
| Ghost resources Σ | A genuine adjunction between two different carriers. Its left adjoint preserves separation and supports one direction of basic update. | Named updates now reuse one theorem about arbitrary large frames. Resource validity and fresh names still need their own arguments. | `InG` supplies the `SubG` path. |
| Storage operations | `InG.read` relates restriction to interpretation at a fixed code type. | The same path selects an operation and its bank. | Whole grammars require further hypotheses for transport. |
| Recursive assumptions σ | Assumptions have polarity. Each judgment admits linear transport. | `transport` follows from a single continuation rule shared by open and closed proofs. | Bind the same hypotheses around the whole specification. |

The new [Lean experiments](../Tests/Modularity/Fiber.lean) include both positive laws and impossibility proofs. A [dependency check](../Tests/Modularity/Integration.lean) follows the bodies of the public frame and update lemmas. The tests establish reuse. They give no estimate of total proof lines saved.

## One change of carrier that works

For `p : SubG X Y` the map `p.put` embeds a valid small resource in a large resource. For a large assertion `Q` and a small assertion `P`, define

```text
restrict Q x  :=  Q (put x)
push P y      :=  ∃ valid x, put x extends to y ∧ P x
```

The extra frame in `push` makes the result upward closed. Both maps use `put`. In [Ghost.Transport](../Noel/Ghost/Transport.lean) they satisfy

```text
push P ⊢ Q             iff  P ⊢ restrict Q
push (own x)           =    own (put x)
push (P ∗ Q)           =    push P ∗ push Q
push (basicUpdate P)   ⊢    basicUpdate (push P)
pull f (push ∘ P)      =    push ∘ pull f P
```

The last line uses an assertion family `P`, with `f` changing ordinary variables. `push_id` and `push_comp` allow repeated changes of carrier. This resembles existential image along a substitution. The proof also needs resource growth, multiplication and validity. The ordinary function-space adjunction alone cannot supply them.

For the update, take an arbitrary large frame `y`. The `SubG.frame` law gives validity of `y` and compatibility with `get y`. Use the small update with that projected frame, then use the law in reverse. This is exactly the reasoning that [`own_update`](../Noel/Ghost/Ownership.lean) no longer repeats. The counter can prove a local change of one worker's cell without inspecting the physical word or the other worker.

**Why avoid projection of arbitrary assertions?** `noProjection` uses two Boolean resources with disjunction as composition and every resource valid. Embed `x` as `(x,false)`. The projection returns the left bit when the right bit is false, and false otherwise. This satisfies every `SubG` law. Extending `(true,false)` to `(true,true)` makes the projected ownership of `true` disappear. That predicate cannot be a Noel assertion. Concrete product projections can have stronger properties.

The adjunction concerns `Assertion X` and `Assertion Y`. Embedding the user component alone gives no map on the codes of existing handles. If two layouts induce different code types, a library is re-instantiated at the new signature.

## Signatures and recursive assumptions

[One membership path](../Noel/Ghost/Signature.lean) selects a bank and restricts an operation consumer. Its interpretation theorem is proved by induction on that path, without a second index category. The [reordered assembly](../Tests/Modularity/Reorder.lean) reuses one generic collection and publication proof with a different layout. No live handle changes type.

[The open judgment](../Noel/Canon/Hypotheses.lean) allows different assumptions, masks and expressions at each input. `select` checks substitution by `Frame.subst`. `linear` uses the pointwise continuation law

```text
∀ x v, P(x,v) ∗ R(x) ⊢ Q(x,v)
─────────────────────────────────────────────────────
J[σ(x)] E(x) e(x) P(x,–) ∗ R(x) ⊢ J[σ(x)] E(x) e(x) Q(x,–)
```

The two sides use the same hypotheses at each point. A completed WP can also enter a proof by `Hypotheses.known`. To see why polarity matters, assume this replacement works inside the antecedent of any wand. Choose its conclusion to be the completed WP. Applying the transformed identity wand would export a local assumption. [`noExport`](../Tests/Modularity/Uniform.lean) refutes this using a local seed claiming a false result for a value and physical adequacy. `noNegative` turns that example into a refutation of the proposed higher-order rule. This is why the term `library w => …` encloses both the callback and the conclusion.

## Cost of the foundation

For independent parameters `slices` proves `solve k (over F) (x,i) = solve k (F x) i` for both extrema of a monotone equation. Substitution on the right reduces by definition. The global construction costs a commuting-square proof. [WP lifting](Fibered.md#wp-lifting) uses the right side directly. The general [fixed-point substitution theorem](Fibered.md#indexed-fixed-points) remains useful when the recursive indices themselves change.

The hardest obligations still sit at their original boundaries. The store must close the correct row and mask. Bind must reflect physical steps. Canon must justify closure compatibility. Adequacy must compose the pool and simulate the machine. More indexing would simplify these proofs only if accompanied by new laws about those operations. No client needs to provide such laws merely to write a specification.
