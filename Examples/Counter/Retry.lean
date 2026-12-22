import Examples.Cell
import Noel.Canon.Stage

/-! The retry algorithm is independent of the invariant representation.
A protocol gives the two atomic operations their client-level contracts. -/
namespace Noel.Shared.Counter
open Cell Iris.BI Iris.Std Noel.Carol Noel.Canon
open scoped Noel.Carol.Local

def loop (tag : Nat) : Expr :=
  .seq .load fun n =>
    .seq (.cas n (n + 1)) fun seen =>
      if seen = n then .ret (n + 1) else .call tag 0

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable {ρ : Code} {tag : Nat} {w : World (lang ρ) A} {R : A} {Q : Nat → A}

abbrev outcome (R : A) (Q : Nat → A) (n seen : Nat) : A :=
  if seen = n then Q (n + 1) else R

structure Protocol (w : World (lang ρ) A) (R : A) (Q : Nat → A) : Prop where
  snapshot : letI := Local.ofWorld w; R ⊢ WP Expr.load { R }
  attempt : letI := Local.ofWorld w; ∀ n, R ⊢ WP (Expr.cas n (n + 1)) { v => outcome R Q n v }

theorem checkBody (p : Protocol w R Q) (tag : Nat) (σ : Stage w) :
    letI := Local.ofStage σ
    (□ ∀ _u : Unit, { R } (Expr.call tag 0) { r => Q r }) ∗ R ⊢
      WP (loop tag) { v => Q v } := by
  letI := Local.ofStage σ
  unfold loop
  iintro ⟨#IH, H⟩
  wp_apply p.snapshot using [H] as n H
  wp_apply (p.attempt n) using [H] as seen H
  by_cases h : seen = n
  · rw [if_pos h]
    wp_ret
    isimp only [outcome, if_pos h] at H
    iexact H
  · rw [if_neg h]
    isimp only [outcome, if_neg h] at H
    iapply IH $$ %()
    iexact H

theorem increment (p : Protocol w R Q) (code : ρ tag 0 = some (loop tag)) :
    letI := Local.ofWorld w
    R ⊢ WP (Expr.call tag 0) { v => Q v } :=
  recursive w ⊤ (fun _ : Unit => .call tag 0) (fun _ => loop tag)
    (fun _ => R) (fun _ => Q) (fun _ => entry code) (fun σ _ => checkBody p tag σ) ()

end Noel.Shared.Counter
