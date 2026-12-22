# What Fiber buys modular libraries

Keep [Fiber](Fibered.md) underneath Noel. Give a library author typed names, ordinary Lean parameters, and a single `uniform =>` binder. Use the following test before introducing another indexed interface. Can it state a preservation law, remove a repeated proof, or rule out a plausible mistake?

## Results

| Change | Mathematical payoff | Proof payoff in this implementation | Interface decision |
|---|---|---|---|
| Ordinary inputs Γ | Pointwise complete BI and substitution. Most naturality equations reduce by definition. | One linear postcondition rule accounts for a frame depending on the input. | Use Lean functions and implicit arguments. |
| Ghost resources Σ | A genuine adjunction between two different carriers. Its left adjoint preserves separation and supports one direction of basic update. | Named updates now reuse one theorem about arbitrary large frames. Resource validity and fresh names still need their own arguments. | Ask for `InG` and choose `SubG` paths at assembly. |
| Formula operations | Inclusion composes. An emitter restricts along inclusions when its argument and output types are fixed. | The emitter equation and the existing `readInject` rule suffice. Most work concerns positivity and agreement. | Write once against `InSig` and compile in the selected assembly. |
| Recursive assumptions σ | Each ambient interpretation is a lifting with linear transport. Assumptions have polarity. | Reuse `Lifting.eval_transport` for framing. Canon still proves the continuation and progress rules. | Bind the same stage around the entire specification. |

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

The proven adjunction concerns `Assertion X` and `Assertion Y`. Changing `U` changes the stored formula type of `Vault.Res U`. A user-resource embedding alone supplies no translation of an installed invariant, masks, worlds or WP.

## Signatures and stages

[`Position.restrict_comp`](../Noel/Vault/Signature.lean) compares two paths to the same emitter. With `D` and `U` fixed it is safe to precompose. The [second assembly](../Tests/Modularity/Reorder.lean) also changes `D = Desc B s` and the resource layout. The same library definition elaborates afresh at both signatures. No allocated receipt moves between them.

[`Stage.lifting`](../Noel/Canon/Stage.lean) selects a stage, mask and expression at each input. `select` checks substitution. `linear` checks the useful rule

```text
∀ x v, P(x,v) ∗ R(x) ⊢ Q(x,v)
─────────────────────────────────────────────────────
run σ(x) E(x) e(x) P(x,–) ∗ R(x) ⊢ run σ(x) E(x) e(x) Q(x,–)
```

The two sides use the same stage at each point. A completed WP can also enter a local stage by `Stage.known`. To see why polarity matters, assume this replacement works inside the antecedent of any wand. Choose its conclusion to be the completed WP. Applying the transformed identity wand would export a local assumption. [`noExport`](../Tests/Modularity/Uniform.lean) refutes this using a local seed claiming a false result for a value and physical adequacy. `noNegative` turns that example into a refutation of the proposed higher-order rule. This is why `uniform =>` binds both callback and conclusion together.

## Cost of the foundation

For independent parameters `slices` proves `solve k (over F) (x,i) = solve k (F x) i` for both extrema of a monotone equation. Substitution on the right reduces by definition. The global construction costs a commuting-square proof. Its additional benefit is the general [fixed-point substitution theorem](Fibered.md#indexed-fixed-points) for other commuting changes of queries. Use the existing global equation for WP and TWP. The stage lifting needs only the continuation rule, so it constructs no new global fixed point.

The hardest obligations still sit at their original boundaries. The store must close the correct row and mask. Bind must reflect physical steps. Canon must justify closure compatibility. Adequacy must compose the pool and simulate the machine. More indexing would simplify these proofs only if accompanied by new laws about those operations. No client needs to provide such laws merely to write a specification.
