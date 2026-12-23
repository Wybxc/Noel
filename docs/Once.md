# A concurrent slot for one reentrant job

Two consumers share a single job. They may race, and the job may call the consumer again. Each consumer has a copy of the handle. Exactly one linear input is deposited in the slot at initialization.

The [HeapLang instantiation](HeapLang.md#four-libraries-on-one-heap) uses the same [job package](../Examples/Once/Offer.lean) and invocation proof. It allocates a slot and a private data address at run time. The rest of this guide follows the smaller single-word model.

Start with the [public operation](../Examples/Once/Slot.lean), then read the [client](../Examples/Once/Client.lean). Both can be checked without the concrete resource model. The [store](../Examples/Once/Store.lean) and [linker](../Examples/Once.lean) supply the implementation.

## Calling the slot

The machine uses zero for empty. A filled word contains the job address plus one. A consumer attempts a single compare-exchange to zero. On success it decodes the observed address and calls it. Results use the same tagging convention, so an actual job returning zero produces the value one.

```lean
def tryRun (f n : Nat) : Expr :=
  .seq (.cas (f + 1) 0) fun seen =>
    if seen = f + 1 then .seq (.call (seen - 1) n) fun v => .ret (v + 1)
    else .ret 0
```

The only connection between the callback and the slot is a key. A successful claim supplies a grant, which pairs a receipt with the actual resource it identifies. The callback package keeps a reusable receipt and the right to call the job given that resource. The two packages hide their witnesses independently.

```lean
abbrev offer [c : Local.Logic] [Local.Calls c.lang]
    (names : Local.Assertion → Local.Assertion) (f : Local.Val)
    (Φ : Local.Val → Local.Val → Local.Assertion) : Local.Assertion :=
  ∃ P, □ names P ∗ □ ∀ n, { P } (f n) { v => Φ n v ∗ P }
```

The caller supplies an assertion family `Φ n v` for the input and decoded result. It can include resources. The callback must also return the private input `P`. A zero result from `tryRun` yields `emp`. A result of `v+1` yields `Φ n v` and the grant. The same `offer` works in a closed contract and inside a recursive group. It needs only the local logic and the language's call operation. The [slot library](../Examples/Once/Slot.lean) defines `dispatch` and `tryRun_spec` in the same section with `[LogicFor w]`. The call to `dispatch` inherits those assumptions.

```lean
theorem tryRun_spec (k : b.Key) (f n : Nat) :
    b.shared k f ∗ offer (b.names k) f Φ ⊢ WP (tryRun f n) { r => outcome b k (Φ n) r } := by
  unfold tryRun
  iintro ⟨Hs,Hoffer⟩
  wp_apply (b.take k f) using [Hs] as seen H
  by_cases h : seen = f + 1
  · rw [ite_eq_left h,h,Nat.add_sub_cancel]
    isimp only [claimed, h, ite_true] at H
    wp_apply (dispatch b Φ k f n) using [Hoffer H] as v H
    wp_ret
    iexact H
  · rw [ite_eq_right h]
    wp_ret
    iempintro
```

In [the shared invocation proof](../Examples/Once/Offer.lean), agreement proves that the callback's precondition and the resource returned by CAS are equal. After rewriting, Carol shows this [checked goal](../Tests/Once.lean).

```text
□Hname : b.names k P
□Hjob : ∀ n, { P } (f n) { v => Φ n v ∗ P }
∗Hdata : P
⊢ WP (f n) { v => Φ n v }
```

The call is `wp_apply Hjob using [Hdata] as v ⟨HΦ,Hdata⟩`. The reusable facts are available automatically. The linear input has to cross the call. Tests reject a different key, a different address, omission of the package, use before agreement, omission of the resource and reuse of a consumed hypothesis.

## Why the three mechanisms matter

| Obligation | Implementation | Failure prevented |
|---|---|---|
| The two consumers cannot each keep the same input. | [Named ownership](../Noel/Ghost/Ownership.lean) allocates a fresh exclusive fragment in the job bank. A separate bank accounts for the physical word. | Duplicating the linear grant contradicts `Memory.exclusive`. |
| The callback uses the input identified by the stored receipt. | [Saved agreement](../Noel/Ghost/Agreement.lean) records the semantic assertion. The [client](../Examples/Once/Slot.lean) uses the same naming law as the directory. | Substituting a different private precondition would violate agreement. |
| The callback may call the consumer while both proofs are still in progress. | [Carol](../Noel/Carol/Recursion.lean) binds one interpretation across the operation, callback and worker. Canon checks a real call step for each entry. | A local hypothesis cannot escape as an established theorem. |

The [slot](../Examples/Once/Store.lean) uses the same syntax as the client.

```lean
abbrev full (k : Name Key) (f : Nat) (P : PropS) : PropS :=
  pt (f+1) ∗ saved k P ∗ P

abbrev row (k : Name Key) (f : Nat) (P : PropS) : PropS :=
  full k f P ∨ pt 0

abbrev shared (k : Name Key) (f : Nat) : PropS :=
  ∃ P, inv ns (row k f P)
```

A receipt already certifies that `P` can be named. The initializer uses that fact to allocate the invariant, then returns a shared handle. The successful CAS returns both the receipt and the resource. Both branches restore the empty state before any callback.

The [concrete client](../Examples/Once/Client.lean) chooses `echo n v := ⌜v = n⌝`. The job counts down and reconstructs its input on return. At zero it calls the worker again. Its linear resource stays framed while the nested worker checks the empty slot. The worker and the job are one simultaneous recursive group. There is no assumed implementation theorem for either member.

```lean
def body (f : Nat) : Request → Expr
  | .worker n => tryRun f n
  | .job 0 => .seq (call f (.worker 0)) fun _ => .ret 0
  | .job (n + 1) => .seq (call f (.job n)) fun v => .ret (v + 1)
```

For a positive input, specialize the reusable contract to the job entry and pass only the linear argument `HP`. Carol matches the shared handle from the persistent context. The continuation receives the equality `hv` and the returned argument.

```lean
      rw [body]
      wp_apply IH $$ %(Request.job n) using [HP] as v ⟨%hv,HP⟩
      wp_ret
      iframe
      ipureintro
      exact congrArg Nat.succ hv
```

## Guarantees and evidence

[`Once.linked`](../Examples/Once.lean) starts with the actual physical word. The proof allocates the job and receipt names, installs the invariant, forks a child and supplies both workers with the same handle.

```lean
theorem linked (f n : Nat) :
    (lang (table f)).Safe (race f n) (f+1) (fun r => r = 0 ∨ r = n+1) :=
  safeWord (run f n)
```

* **All inputs and schedules.** Every reachable thread is a value or can step. If the main thread returns, its result is zero or `n+1`. The fork rule allows the child to run beyond the parent's return.
* **Resource exclusion.** `winner` recovers the named resource for a nonzero result. `atMostOne` proves that two simultaneously owned outcomes for the installed task cannot both be nonzero. The public safety theorem observes only the main result. The child discharges its own fork postcondition.
* **Executed schedules.** The [explorer](../scripts/Modularity.lean) uses certified transitions of the same program for `(address,input)` equal to `(0,0)`, `(0,1)`, `(7,2)` and `(17,4)`. All 12,676 schedules complete within the chosen bounds. The parent wins 2,435 and the child 10,241. Every run has one successful claim, two failed attempts including reentry, the correct countdown by the winner, and a final empty slot. Replacing CAS with a load exposes a duplicate result. Removing the job entry blocks only a filled slot.
* **Scope.** This is a one-shot slot. There is no concurrent refill or join, and the proof makes no general termination or fairness claim.

The [dependency tests](../Tests/Modularity/Integration.lean) follow proof terms from the closed theorem to the concrete operations and the generic soundness theorems. Run `lake build`, `python3 scripts/check.py --strict` and `lake env lean --run scripts/Modularity.lean`.
