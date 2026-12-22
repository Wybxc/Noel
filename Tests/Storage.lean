import Examples.Lock

namespace Noel.Tests.Storage
open Iris.BI Iris.Std Noel.Carol
variable {U A : Type} [Noel.BI A] [Persistence A] [Noel.Affine A] [MaskedUpdate A]
variable (V : Vault U A) {L : Language} (w : World L A)

theorem callback (x : U) (f : L.Expr) (Q : L.Val → A) :
    V.Storable iprop(V.own x ∗ □ WP[w] f {{ Q }}) := by
  fail_if_success have _ : V.Rep iprop(V.own x ∗ □ WP[w] f {{ Q }}) := inferInstance
  fail_if_success have _ : V.Storable (WP[w] f {{ Q }}) := inferInstance
  exact inferInstance

/- Being able to pack the current witness does not justify replacing it
with an arbitrary new witness on the next release. -/
example (x : Nat → U) (f : Nat → L.Expr) (Q : L.Val → A) :
    ∀ n, V.Storable iprop(V.own (x n) ∗ □ WP[w] (f n) {{ Q }}) := by
  fail_if_success
    have _ : V.Storable iprop(∃ n : Nat, V.own (x n) ∗ □ WP[w] (f n) {{ Q }}) := inferInstance
  intro n
  exact inferInstance

example (P : A) : V.Storable P → V.Storable P := by
  fail_if_success have _ : V.Storable P := inferInstance
  exact id

open scoped Noel.Carol.Local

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
  fail_if_success wp_apply (invoke f code) using [] as v H
  wp_apply (invokeAt code f) using [] as v H
  iexact H

open Shared Cell Ghost in
example [m : Model] {Role : Type} [InG User Role Memory] (γ : Name Role) (n : Nat) :
    Shared.V.Storable (own γ (Memory.fragment n)) := inferInstance

end Noel.Tests.Storage
