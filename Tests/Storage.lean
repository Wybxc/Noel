import Examples.Lock

namespace Noel.Tests.Storage
open Iris.BI Iris.Std Noel.Carol
variable {U A : Type} [Noel.BI A] [Persistence A] [Noel.Affine A] [MaskedUpdate A]
variable (V : Vault U A) {L : Language} (w : World L A)
open scoped Noel.Carol.Local

theorem callback (x : U) (f : L.Expr) (Q : L.Val → A) :
    letI := Local.ofWorld w
    V.Storable (V.own x ∗ □ WP f { v => Q v }) := by
  letI := Local.ofWorld w
  fail_if_success have _ : V.Rep (V.own x ∗ □ WP f { v => Q v }) := inferInstance
  fail_if_success have _ : V.Storable (WP f { v => Q v }) := inferInstance
  exact inferInstance

/- Being able to pack the current witness does not justify replacing it
with an arbitrary new witness on the next release. -/
example (x : Nat → U) (f : Nat → L.Expr) (Q : L.Val → A) :
    letI := Local.ofWorld w
    ∀ n, V.Storable (V.own (x n) ∗ □ WP (f n) { v => Q v }) := by
  letI := Local.ofWorld w
  let any : A := ∃ n : Nat, V.own (x n) ∗ □ WP (f n) { v => Q v }
  fail_if_success have _ : V.Storable any := inferInstance
  intro n
  exact inferInstance

example (P : A) : V.Storable P → V.Storable P := by
  fail_if_success have _ : V.Storable P := inferInstance
  exact id

open Shared Shared.SpinLock Cell in
example [m : Model] [Ghost.InG User Ticket Memory] [p : Program] (P : PropS) :
    isLock P ∗ locked ∗ P ⊢ WP (Expr.store 0) { emp } := by
  iintro ⟨#HL,Ht,HP⟩
  fail_if_success wp_apply (release P) using [HP] as v Hv
  wp_apply (release P) using [Ht HP] as v Hv
  iexact Hv

open Shared Shared.SpinLock Shared.LockClient Cell in
example [m : Model] [Ghost.InG User Ticket Memory] [Ghost.InG User Payload Memory]
    [p : Program] {tag : Nat} (code : p.code tag 0 = some (spin tag)) :
    uniform => ∀ f : Expr, isLock (payload dataWord f) ⊢ WP (withLock tag f) { emp } := by
  wp_library
  intro f
  iintro #HL
  have closed := (letI := inWorld (world p.code); invoke code f)
  fail_if_success wp_apply closed using [] as v H
  wp_apply (invoke code f) using [] as v H
  iexact H

open Shared Cell Ghost in
example [m : Model] {Role : Type} [InG User Role Memory] (γ : Name Role) (n : Nat) :
    Shared.V.Storable (own γ (Memory.fragment n)) := inferInstance

end Noel.Tests.Storage
