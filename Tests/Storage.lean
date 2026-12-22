import Examples.Lock
import Examples.Landin.Interface

namespace Noel.Tests.Storage
open Iris.BI Iris.Std Noel.Carol
open Ghost
open scoped Noel.Carol.Local

variable {s : Signature} {R M : Type} [RA M] [InG s R M] (γ : Name R)
variable {L : Language} (w : World L (iProp s))

section Display
variable (N : Namespace) (P Q : iProp s) (E F : CoPset)
variable {K : Type} [InG s K (Saved Unit)] (k : Name K)

/-- info: inv N (P ∗ □ Q) : iProp s -/
#guard_msgs in
#check inv N (P ∗ □ Q)

/-- info: Storable (P ∨ Q) (P ∗ Q) : Prop -/
#guard_msgs in
#check Storable (P ∨ Q) (P ∗ Q)

/-- info: saved k (P ∧ □ Q) : iProp s -/
#guard_msgs in
#check saved k (P ∧ □ Q)

/-- info: savedPred k fun _x => P ∗ □ Q : iProp s -/
#guard_msgs in
#check savedPred k (fun _x : Unit => P ∗ □ Q)

/-- info: inv N (P ={E,F}=∗ Q) : iProp s -/
#guard_msgs in
#check inv N (P ={E,F}=∗ Q)

/-- info: ⊢ P ={E,F}=∗ Q : Prop -/
#guard_msgs in
#check P ={E,F}=∗ Q

example : inv N (P ={E}=∗ Q) = inv N (P -∗ |={E}=> Q) := rfl
example : inv N (P ==∗ Q) = inv N (P -∗ |==> Q) := rfl
example : inv N (¬P) = inv N (P → ⌜False⌝) := rfl
example : ∀ p : Prop, (¬p) = (p → False) := fun _ => rfl

end Display

/- The carrier is inferred from P even when the signature argument of
the surrounding operation is still unknown. -/
example {P Q : iProp s} [Storable P] [Storable Q] : Storable (P ∧ Q) := inferInstance
example {P Q : iProp s} [Storable P] [Storable Q] : Storable (P ∨ Q) := inferInstance
example (P : iProp s) [Storable P] : Storable (∀ n : Nat, ⌜n = 0⌝ ∗ P) := inferInstance
example (N : Namespace) (P Q : iProp s) :
    inv N (P → Q) ⊢ inv N (P → Q) := by iintro H; iexact H

library w where
  theorem callback (x : M) (f : L.Expr) (Q : L.Val → iProp s) :
      let P : iProp s := own γ x ∗ □ WP f { v => Q v }
      Storable P P := by
    fail_if_success have _ : Storable (own γ x ∗ □ WP f { v => Q v }) := inferInstance
    fail_if_success have _ : Storable (WP f { v => Q v }) (WP f { v => Q v }) := inferInstance
    exact inferInstanceAs (Storable (own γ x ∗ □ WP f { v => Q v })
      (own γ x ∗ □ WP f { v => Q v }))

  /- Packing a particular witness does not permit a different callback on release. -/
  example (x : Nat → M) (f : Nat → L.Expr) (Q : L.Val → iProp s) :
      ∀ n, let P : iProp s := own γ (x n) ∗ □ WP (f n) { v => Q v }
           Storable P P := by
    let any : iProp s := ∃ n : Nat, own γ (x n) ∗ □ WP (f n) { v => Q v }
    fail_if_success have _ : Storable any any := inferInstance
    exact fun n => callback γ w (x n) (f n) Q

example (P : iProp s) : Storable P → Storable P P := by
  fail_if_success have _ : Storable P P := inferInstance
  intro h
  exact inferInstance

section
open Shared Shared.SpinLock Shared.LockClient Cell
variable [m : Model] [Ghost.InG resources Ticket Memory] [p : Program]

library (world p.code) where
  example (P : PropS) :
      isLock P ∗ locked ∗ P ⊢ WP (Expr.store 0) { emp } := by
    iintro ⟨#HL,Ht,HP⟩
    fail_if_success wp_apply (release P) using [HP] as v Hv
    wp_apply (release P) using [Ht HP] as v Hv
    iexact Hv

variable [Ghost.InG resources Payload Memory] {tag : Nat}

library (world p.code) where
  example (code : p.code tag 0 = some (spin tag)) (f : Expr) :
      isLock (payload dataWord f) ⊢ WP (withLock tag f) { emp } := by
    iintro #HL
    have sealedProof := (letI : Canon.Hypotheses (world p.code) := .closed; invoke code f)
    fail_if_success wp_apply sealedProof using [] as v H
    wp_apply (invoke code f) using [] as v H
    iexact H
end

end Noel.Tests.Storage

/- Without a declaration context a concrete machine cannot silently
choose the empty hypotheses, even for an entirely named predicate. -/
open Noel Noel.Carol Noel.Shared Noel.Cell Iris.BI
open scoped Noel.Carol.Local

/-- error: No program environment. Put the declaration in `library w where`, use `closed w where` for a completed judgment, or supply a generic `[c : Logic]`. -/
#guard_msgs (error, drop info) in
#check WP Expr.load { emp }

example (_ρ : Code) : True := by
  letI : Model := singleWord
  letI : Program := ⟨_ρ⟩
  fail_if_success have _ := (inferInstance : Local.Logic)
  fail_if_success have _ := (inferInstance : Canon.Hypotheses (world _ρ))
  fail_if_success have _ : PropS := WP Expr.load { emp }
  fail_if_success have _ : PropS := Landin.ReturnsZero 0
  fail_if_success have _ := Landin.applyLoaded 0
  trivial
