import Noel.Core.FixedPoint

/-! Substitution acts on parameters. Restricting the recursive state itself
can remove an edge, even if both step functions are monotone. -/
namespace Noel.Tests.Indexed
open Noel.Fiber

local instance truth : Complete Prop where
  entails P Q := P → Q
  meet S := ∀ P, S P → P
  join S := ∃ P, S P ∧ P
  refl := id
  trans := fun f g => g ∘ f
  antisymm := fun f g => propext ⟨f,g⟩
  meet_spec := ⟨fun h p hp a => h a p hp, fun h a p hp => h p hp a⟩
  join_spec := ⟨fun h p hp a => h ⟨p,hp,a⟩, fun h ⟨p,hp,a⟩ => h p hp a⟩

/-- At true the next query is false. At false we observe a constant result. -/
private def jump (result : Prop) (X : Bool → Prop) (b : Bool) : Prop :=
  if b then X false else result

private def loop (X : Unit → Prop) : Unit → Prop := X
private def point (_ : Unit) := true

private theorem jump_mono (p : Prop) : FP.Mono (jump p) := by
  intro X Y h b
  cases b
  · exact id
  · exact h false

theorem loop_mono : FP.Mono loop := fun {_ _} h => h

theorem lost_edge_greatest : pull point (FP.greatest (jump False)) ≠ FP.greatest loop := by
  intro eq
  have yes : FP.greatest loop () :=
    FP.coinduct (X := fun _ => True) (F := loop) (fun _ => id) () trivial
  rw [← eq] at yes
  have step := FP.unroll (jump_mono False)
  exact step false (step true yes)

theorem lost_edge_least : pull point (FP.least (jump True)) ≠ FP.least loop := by
  intro eq
  have no : FP.least loop () → False :=
    FP.induct (X := fun _ => False) (F := loop) (fun _ => id) ()
  rw [← eq] at no
  have step := FP.rollLeast (jump_mono True)
  exact no (step true (step false trivial))

end Noel.Tests.Indexed

namespace Noel.Tests.Indexed
open Noel.Fiber

/-- Repeated parameters do not force the recursive states to coincide. -/
example {I A : Type} [Complete A] (F : Bool → (I → A) → I → A)
    (m : ∀ b, FP.Mono (F b)) (k : FP.Kind) :
    pull (extend (fun _ : Bool => true)) (FP.solve k (FP.over F)) =
      FP.solve k (FP.over (fun _ : Bool => F true)) :=
  FP.over_subst k m _

example {I A : Type} [Complete A] (F : Bool → (I → A) → I → A)
    (m : ∀ b, FP.Mono (F b)) (k : FP.Kind) :
    pull (extend (fun x : Empty => x.elim)) (FP.solve k (FP.over F)) =
      FP.solve k (FP.over (fun x : Empty => F x.elim)) :=
  FP.over_subst k m _

end Noel.Tests.Indexed
