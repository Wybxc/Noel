# Modular higher-order specifications

## Recursive callbacks through a separate map library

Consider `copy (node xs)`. Its only entry step invokes `map copy xs`. To prove the call by a library theorem, the theorem must accept a specification of `copy` before that specification has been exported. Feeding a local recursive assumption to a theorem demanding the final WP would be circular.

The [library interface](../Examples/Map/Interface.lean) quantifies over one proof stage `σ : Stage w`. The callback and the library conclusion use the same stage. The only change to ordinary specification syntax is the argument in brackets.

```lean
abbrev Callback (σ : Stage w) (f : Tree → Expr) (g : Tree → Tree) (R : A) : A :=
  iprop(□ ∀ x, SPEC[σ] { R } (f x) {{ y, ⌜y = g x⌝ ∗ R }})

def MapSpec (m : MapOp) (w : World (lang m) A) : Prop :=
  ∀ (σ : Stage w) (f : Tree → Expr) (g : Tree → Tree) (R : A) (xs : List Tree),
    Callback σ f g R ∗ R ⊢ WP[σ] (m f xs) {{ t, ⌜t = Tree.node (xs.map g)⌝ ∗ R }}
```

[Canon.Stage](../Noel/Canon/Stage.lean) has two instantiations of this single rule. At `closed` the claim reduces to ordinary WP. At `under S` the claim is membership in the least closure `sat w S`. A provider uses return, certified steps, completed specifications and linear sequencing in either case. In a local cut, the main residual is plugged back into the evaluation context. A single continuation is retained. The local closure already contains this layer.

[The provider](../Examples/Map/Provider.lean) recurses on the list spine. Its two `wp_apply` calls transfer the same resource through the head and the tail. The first call returns the resource required by the second. Carol frames persistent premises from the intuitionistic context and splits off only the named spatial arguments.

[The client](../Examples/Map/Client.lean) imports the interface alone. Its proof is parametric in the code of `map`. It specializes the theorem to the identity function and uses `List.map_id`. No induction on the recursive tree is involved. `Canon.recursive` checks the physical entry step, supplies a reusable callback contract with the original spatial precondition and discharges the entire group through `wp_group`. [Linking](../Examples/Map.lean) supplies the concrete traversal theorem. An ordinary caller sees no stage parameter.

### Why the extra quantifier matters

Every seed belongs to its own closure, even a seed promising safety for an unimplemented call. Only the group theorem checks that the seed makes real progress. There is no conversion from an arbitrary local claim to a completed WP. [The regression](../Tests/Stage.lean) checks the closed reduction and rejects accidental definitional identification of a local claim with WP or with a physical step.

A pre-existing opaque library exposing only an ordinary WP theorem cannot be used with an unfinished callback on that evidence alone. Its provider must export the uniform theorem once. Completed WP facts can enter either stage by `Stage.known`. This design concerns partial correctness. Recursive total specifications need a separate decreasing argument.

### Proof status

The stage definitions, the local assumption, its reusable packaging and the abstract body of `copy` are checked. The provider uses R2 for the closed case of sequencing. Export of the recursive specification uses G1. See the [proof ledger](ProofStatus.md) for the dependencies of each instance.
