# Exploring a HOL implementation of Noel

**Target.** Express Noel in ordinary classical higher-order logic. Use HOL4 for the first experiments. Borrow the distinction between data and typing obligations from dependently typed higher-order logic (DHOL). Keep dependent notation in the front end and discharge the resulting obligations with the existing HOL kernel.

**Status.** The [Lean representation interface](../Noel/Vault/Representation.lean) now supports transport without changing a stored code. An [optional HOL4 script](../Examples/HOL4.sml) replays the generic equality rule and checks five finite examples. The proposed port is a direct formalization in HOL. No DHOL elaborator or Lean translator is assumed. No HOL installation is required to build the Lean project.

## Start with a handle

Suppose a library allocates an invariant for `P`. A client later proves `P ⊣⊢ Q` and wants to use the handle at `Q`. Noel has two relevant equalities.

1. Antisymmetry gives equality of the semantic assertions `P = Q`.
2. The handle contains a particular representation `c`. Agreement refers to equality of these codes.

The first fact lets the client prove `denote c = Q` using the original theorem `denote c = P`. It cannot identify `c` with a second code chosen independently for `Q`. For instance, `P` and `P ∧ P` can describe the same resources using different syntax trees.

In Lean [the storage judgment](../Noel/Vault/Representation.lean) proves that `Storable P emp` is equivalent to the existence of an exact code. The argument uses the valid unit. [The invariant interface](../Noel/Vault/Invariant.lean) keeps a particular witness under an existential. For agreement on semantic arguments, [the atom](../Noel/Ghost/Ownership.lean) uses classical choice and checks that the chosen code denotes its input. This supports rewriting equal inputs independently of how representability was proved.

The corresponding HOL interface keeps the code in the term and the evidence in a theorem. In the equations below, `V` and the resource operations are fixed parameters. `c` ranges over well-formed codes and `P` over valid assertions.

```text
Rep V P c         ≡ denote V c = P
Representable V P ≡ ∃c. Rep V P c
Convert V P c     ≡ □ ((P -∗ denote V c) ∧ (denote V c -∗ P))
Storable V P H    ≡ H ⊢ ∃c. Convert V P c
Inv V N P         ≡ □ ∃c. Convert V P c ∗ token V N c

Rep V P c ∧ P = Q  ⇒  Rep V Q c
```

A proof of `Representable V P` can introduce a fresh witness by existential elimination. To use a handle that **already exists**, open the package that binds its code and reuse that witness. Choosing again from the existential loses the connection to the token. For saved families choose each representative by Hilbert choice on the same denotation predicate. Equal arguments then select equal representatives. Equality of arbitrary representatives still does not follow.

## What dependent HOL contributes

There are three languages in play. HOL is the host logic. Noel's BI is an assertion language defined inside that host. A [programming language](../Noel/Program/Language.lean) supplies expressions, values, states and physical steps. Changing the host's treatment of dependent data imposes no typing discipline on the programs being verified.

In the [DHOL proposal](https://doi.org/10.1145/3771725), types may mention terms and functions can have dependent results. Logical formulas still have Boolean type. This separates choices that are easy to conflate when porting Lean records.

| Construct | Meaning for the port | Example |
|---|---|---|
| `Π x : X. B x` | A function together with the obligation that each result is admissible | A family choosing a representation for each argument |
| `∀ x : X. p x` | A host proposition | Every chosen code denotes the intended predicate |
| A dependent pair, when needed | Witness data and a condition on that data | A code paired with its interpretation theorem |
| `∃ x : X. p x` | A host proposition asserting existence | Some representation exists |
| `all P` and `someOf P` | Meet and join returning a Noel assertion | Quantifiers inside an invariant |
| `P ⊢ₙ Q` | A host proposition about two assertions | A frame or update rule |

### Conversion becomes a proof obligation

Consider `v : Vec (n + m)` at a use site expecting `Vec (m + n)`. An intensional treatment records a transport along commutativity. Extensional DHOL permits conversion when the equality of the indices is derivable in the current context. Finding that equality can require arbitrary theorem proving. [The original presentation, §3 and Example 2](https://arxiv.org/pdf/2305.15382#page=7), explains the resulting undecidability of type checking.

For Noel, generate the equality as an explicit obligation. Lean consumes the equality in `Rep.transport`. In HOL the same step composes two equality theorems about an unchanged term. A tactic may search for either theorem, but a successful application must supply the actual derivation. A timeout or an unresolved obligation leaves the goal open. We make no general decidability claim for checking arbitrary DHOL inputs.

### Erase the dependency and retain its domain

A partial equivalence relation (PER) is symmetric and transitive. It need only be reflexive on its domain. The [erasure translation, Definition 1](https://arxiv.org/pdf/2305.15382#page=8), assigns a simple carrier `|A|` and a relation `R_A` on it to each source type. Write `D_A x = R_A x x`. For an ordinary refinement this amounts to equality restricted to a predicate.

```text
|Vec n|            = list α
R_(Vec n) v w      ≡ v = w ∧ length v = n
R_(Good M) r s     ≡ r = s ∧ valid M r
R_(Rep V P) c d    ≡ c = d ∧ Rep V P c

|Π x : X. B x|     = |X| → |B|
R_Π f g            ≡ ∀x y. R_X x y ⇒ R_(B x) (f x) (g y)
```

The last equation requires a common erased result type and stability of the result relation under related inputs. It checks that functions respect the relation. Two functions can agree at every admissible input and disagree outside the domain. Pointwise HOL equality on the entire raw carrier would be too strong in that case. For the first port, use equality restricted by domain predicates for data and canonical representatives for assertions and predicate families.

The [translation theorems, §5](https://arxiv.org/pdf/2305.15382#page=11), concern the specified DHOL calculus. The reverse direction assumes well-formed source declarations and a well-typed conjecture. Erasing a Lean development with universes, inductive families, tactics and typeclasses does not inherit these theorems. [Subtyping in DHOL](https://arxiv.org/abs/2507.02855) treats refinements and quotients uniformly. Quotienting Vault codes by denotation would change the agreement protocol and is excluded here.

### Empty domains and choice

[HOL4 type definitions](https://github.com/HOL-Theorem-Prover/HOL/blob/61058e3f0d4c7ad6b4e5ea0211c2b635b1b22b80/Manual/Description/system.smd#L1550-L1570) require an inhabited subset with a closed defining predicate. A domain inside a fixed carrier can still be empty or vary with a term parameter. Encode `Fin n` by `i < n` on naturals. At zero, the guarded universal is true and the guarded existential is false. An empty group of recursive specifications similarly contributes the bottom assertion to every query.

```text
∀ x : X. p x     ↦  ∀x. D_X x ⇒ p x
∃ x : X. p x     ↦  ∃x. D_X x ∧ p x
```

HOL choice returns a term of the carrier even when the predicate is empty. To use `@x. D_X x ∧ p x` as an admissible witness, first prove `∃x. D_X x ∧ p x`. This is an evidence requirement in the port. Choice is a [separate extension studied for DHOL](https://easychair.org/publications/paper/lRJ1). The same distinction explains why a total HOL term of type `code` cannot by itself witness representability of an arbitrary WP.

## Applying the translation to Noel

### Core and Fiber

Fix ordinary HOL carrier types first. Pass the resource operations `M` as a record and their laws as theorem premises. This lets two algebras share a carrier. A new HOL type cannot depend on a free term `M`. In particular, the fact that the unit is valid solves inhabitation but does not close the predicate defining a type.

Represent an assertion by `P : resource → bool`. Require the following two properties, where `extends M r s` means that adding some frame to `r` produces `s`.

```text
Assert M P ≡ (∀r. P r ⇒ valid M r) ∧
             (∀r s. P r ∧ valid M s ∧ extends M r s ⇒ P s)
```

The first conjunct fixes the value at every invalid resource to false. Hence equality on valid resources gives ordinary function equality. The second is the upward closure of [Noel assertions](../Noel/Core/Resource.lean). Every connective must preserve both properties. In particular, even the empty meet denotes `valid M`. Omitting the validity guard would make it true at invalid resources.

For a context domain `D : γ → bool`, use `X : γ → resource → bool` with `Assert M (X x)` at every coordinate and bottom outside `D`. A substitution `f : δ → γ` has the obligation `∀y. E y ⇒ D (f y)`. The implementation of pullback restricts the result to the source domain. For these equality-based domains the following operations are canonical.

```text
(pull f X) y r        = E y ∧ X (f y) r
(existsAlong f Y) x r = D x ∧ (∃y. E y ∧ f y = x ∧ Y y r)
(forallAlong f Y) x r = D x ∧ valid M r ∧ (∀y. (E y ∧ f y = x) ⇒ Y y r)
```

Here `X` lives over `D` and `Y` over `E`. With a missing preimage the two adjoints return bottom and top respectively at a live coordinate. Recover both adjunctions in [Fiber](../Noel/Core/Fiber.lean) before porting the [indexed fixed points](Fibered.md#indexed-fixed-points). Only an external parameter is freely substitutable. Restricting the recursive query space still requires a commuting square.

### Fixed points, updates and WP

Let `Fam X` assert canonicality over the query domain and let `≤` be pointwise implication. Require `F` to preserve `Fam` and to be monotone on such families. Use the complete lattice of admissible candidates.

```text
ν F = join { X | Fam X ∧ X ≤ F X }
μ F = meet { X | Fam X ∧ F X ≤ X }
```

The join and meet have the domain and validity guards above. At an invalid resource the identity operator admits an unconstrained post-fixed candidate that is true there. Taking the raw join would yield a noncanonical result. The [HOL4 example](../Examples/HOL4.sml) isolates this one coordinate.

Instantiate the expression, value and state types for one language. Pass `ofVal`, `toVal`, `step` and the language laws as data and premises over these types. Use the [HeapLang transition relation](../Noel/HeapLang/Semantics.lean) with an extensional finite map for the physical state. The three program carriers are inhabited there. Generalizations to empty program carriers require explicit domains throughout the transition and value relations.

* **Updates.** Use the same varying pair of masks and the same pool formula as [Vault](../Noel/Vault/Update.lean). Restrict the output to the live context. A change of parameter supplies no token or ownership.
* **Program.** Use a product of mask, expression and postcondition for each query. Restrict posts to assertion-valued functions. Quantify over admissible posts in auxiliary rules. Compute both fixed points over the full recursive query space, including each child's own postcondition. Derive the [parameterized rules](../Noel/Program/Lifting.lean) by selecting the world and entry query pointwise.
* **Canon.** Use a domain predicate on input indices and take the direct image of preconditions along the entry map. A missing entry contributes bottom. Duplicate queries join their preconditions. The closure and the obligation to take a physical step before recursive use are unchanged.
* **Adequacy.** Represent finite reachability inductively. Total correctness requires accessibility from the initial pool with successors as smaller arguments. Global well-foundedness of the entire language would rule out unrelated divergent programs.

### Vault and Carol

Use the existing [well-founded tree plan](Design.md#port-to-hol) for codes. Fix the signature and its argument positions first. Instantiate the user resource carrier on the resulting codes. If the tree representation uses a domain predicate, include well-formedness in `Rep`, table validity and saved families. Keep pure leaves Boolean. Give the representation of every stored subformula a structural correctness theorem. Never construct a code from an arbitrary semantic predicate by choice.

In a HOL front end, keep the code term and its theorem together in the tactic state. A rule application supplies a term, a theorem of membership and any conversion theorem needed at the use site. For a failed match, report the unresolved membership or equality. For a successful match, apply the ordinary kernel inference rules and discard the search trace. Conditional theorems must retain their premises. A Lean declaration still depending on `sorryAx` supplies no HOL certificate.

This separates discovery from checking. The [current Lean proof mode](../Noel/Carol) uses Jingle's named contexts and rule search. A HOL tactic can have a different implementation while exposing the same contract, frame, return and call operations. An author should never have to write a PER, a code selection path or a typing derivation in a client specification.

## Reproduce the probe

With HOL4's `bin` directory on the path, run this command from the project root.

```sh
hol --noconfig -q Examples/HOL4.sml </dev/null
```

The script runs in a fresh session without exporting a theory. It was tested with [HOL4 Trindemossen 2](https://github.com/HOL-Theorem-Prover/HOL/tree/61058e3f0d4c7ad6b4e5ea0211c2b635b1b22b80). This optional experiment is separate from the Lean build and axiom audit.

First, kernel equality transitivity and discharge reconstruct an implication for arbitrary `denote`, `c`, `P` and `Q`. The script checks the unchanged argument and the absence of open hypotheses.

```text
⊢ denote c = P ⇒ P = Q ⇒ denote c = Q
```

Next, [HOL4 EVAL](https://github.com/HOL-Theorem-Prover/HOL/blob/61058e3f0d4c7ad6b4e5ea0211c2b635b1b22b80/help/Docfiles/bossLib.EVAL.md) checks five closed propositions. A result other than true stops the script with an error.

| Example | What it detects |
|---|---|
| Empty Boolean domain | Unrestricted quantification would supply a spurious inhabitant. |
| Two functions on the subdomain `{T}` | Raw equality compares the functions at an irrelevant input. |
| Conjunctions encoded by `[T]` and `[T,T]` | Equal truth values need not imply code agreement. |
| A fixed list used for two equal propositions | Rewriting the meaning leaves the chosen list intact. |
| Greatest fixed point of identity at an invalid coordinate | Including noncanonical candidates changes the join. |

The list example models just one aspect of code identity. The full formula grammar and invariant store remain future milestones.

## Next experiments and exit criteria

| Order | Artifact | Acceptance test |
|---|---|---|
| 1 | Core resource predicates and Fiber | Prove closure of the BI operations and both adjunctions. Test a duplicated input, a missing preimage and an empty context. |
| 2 | Indexed fixed points and updates | Reproduce [the lost-edge counterexample](../Tests/Indexed.lean) and [the mask swap](../Tests/Updates.lean). Recover the closed formula from the indexed one. |
| 3 | Open WP and Canon | Derive both unfoldings and the contextual frame rule. Check rejection of the missing entry, then replay the non-tail body with its group hypothesis. |
| 4 | Vault representations | Implement a stored predicate family with two distinct encodings. Rewriting must preserve the allocated handle. An arbitrary semantic WP must still require independent representation evidence. |
| 5 | Contract and proof front end | Replay the [two-call client](../Examples/Twice.lean) with the same logical premises. Compare the generated goals, including failure on an unproved conversion. |

Record any assumed provider or simulation laws as named theorem premises. Compare against the [Lean proof overview](ProofStatus.md) after each milestone. Claim a closed safety or termination result only after the corresponding HOL obligations are discharged.
