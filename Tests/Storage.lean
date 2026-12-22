import Examples.Shared.SpinLock

namespace Noel.Tests.Storage
open Iris.BI Iris.Std Noel.Carol
variable {U A : Type} [Noel.BI A] [Persistence A] [Noel.Affine A] [MaskedUpdate A]
variable (V : Vault U A) {L : Language} (w : World L A)

theorem callback (x : U) (f : L.Expr) (Q : L.Val → A) :
    V.Storable iprop(V.own x ∗ □ WP[w] f {{ Q }}) := by
  fail_if_success have _ : V.Rep iprop(V.own x ∗ □ WP[w] f {{ Q }}) := inferInstance
  fail_if_success have _ : V.Storable (WP[w] f {{ Q }}) := inferInstance
  exact inferInstance

example (P : A) : V.Storable P → V.Storable P := by
  fail_if_success have _ : V.Storable P := inferInstance
  exact id

open Shared Shared.SpinLock Cell in
example {ρ : Code} (P : PropS) :
    isLock P ∗ locked ∗ P ⊢ WP[world ρ] (Expr.store 0) {{ _, emp }} := by
  iintro ⟨#HL,Ht,HP⟩
  fail_if_success wp_apply (release P) using [HP] as v Hv
  wp_apply (release P) using [Ht HP] as v Hv
  iexact Hv

end Noel.Tests.Storage
