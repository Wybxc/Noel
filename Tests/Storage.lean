import Examples.Lock

namespace Noel.Tests.Storage
open Iris.BI Iris.Std Noel.Carol
open Ghost
open scoped Noel.Carol.Local

variable {s : Signature} {R M : Type} [RA M] [InG s R M] (γ : Name R)
variable {L : Language} (w : World L (iProp s))

/- The carrier is inferred from P even when the signature argument of
the surrounding operation is still unknown. -/
example {P Q : iProp s} [Storable P] [Storable Q] : Storable (P ∧ Q) := inferInstance
example {P Q : iProp s} [Storable P] [Storable Q] : Storable (P ∨ Q) := inferInstance
example (P : iProp s) [Storable P] : Storable (∀ n : Nat, ⌜n = 0⌝ ∗ P) := inferInstance
example (N : Namespace) (P Q : iProp s) :
    inv N (P → Q) ⊢ inv N (P → Q) := by iintro H; iexact H

theorem callback (x : M) (f : L.Expr) (Q : L.Val → iProp s) :
    letI := Local.ofWorld w
    let P : iProp s := own γ x ∗ □ WP f { v => Q v }
    Storable P P := by
  letI := Local.ofWorld w
  fail_if_success have _ : Storable (own γ x ∗ □ WP f { v => Q v }) := inferInstance
  fail_if_success have _ : Storable (WP f { v => Q v }) (WP f { v => Q v }) := inferInstance
  exact inferInstanceAs (Storable (own γ x ∗ □ WP f { v => Q v })
    (own γ x ∗ □ WP f { v => Q v }))

/- Packing a particular witness does not permit a different callback on release. -/
example (x : Nat → M) (f : Nat → L.Expr) (Q : L.Val → iProp s) :
    letI := Local.ofWorld w
    ∀ n, let P : iProp s := own γ (x n) ∗ □ WP (f n) { v => Q v }
         Storable P P := by
  letI := Local.ofWorld w
  let any : iProp s := ∃ n : Nat, own γ (x n) ∗ □ WP (f n) { v => Q v }
  fail_if_success have _ : Storable any any := inferInstance
  exact fun n => callback γ w (x n) (f n) Q

example (P : iProp s) : Storable P → Storable P P := by
  fail_if_success have _ : Storable P P := inferInstance
  intro h
  exact inferInstance

open Shared Shared.SpinLock Cell in
example [m : Model] [Ghost.InG resources Ticket Memory] [p : Program] (P : PropS) :
    isLock P ∗ locked ∗ P ⊢ WP (Expr.store 0) { emp } := by
  iintro ⟨#HL,Ht,HP⟩
  fail_if_success wp_apply (release P) using [HP] as v Hv
  wp_apply (release P) using [Ht HP] as v Hv
  iexact Hv

open Shared Shared.SpinLock Shared.LockClient Cell in
example [m : Model] [Ghost.InG resources Ticket Memory] [Ghost.InG resources Payload Memory]
    [p : Program] {tag : Nat} (code : p.code tag 0 = some (spin tag)) :
    uniform => ∀ f : Expr, isLock (payload dataWord f) ⊢ WP (withLock tag f) { emp } := by
  wp_library
  intro f
  iintro #HL
  have closed := (letI := Local.closed (world p.code); invoke code f)
  fail_if_success wp_apply closed using [] as v H
  wp_apply (invoke code f) using [] as v H
  iexact H

end Noel.Tests.Storage
