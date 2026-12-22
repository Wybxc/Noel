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

/-- A client needs the same evidence if the initial state is on the right. -/
theorem installRight :
    library w => ∀ (E : CoPset) (N : Namespace) (e : L.Expr) (P Q : iProp s) [Storable Q],
      (□ WP e { P }) ⊢ |={E}=> inv N (Q ∨ □ WP e { P }) := by
  wp_library
  intro E N e P Q _
  apply inv_alloc_from
  iintro H
  iright
  iexact H

example (_e : L.Expr) (_P Q : iProp s) [Storable Q] : library w => True := by
  wp_library
  fail_if_success have _ : Storable (Q ∨ □ WP _e { _P }) Q := inferInstance
  fail_if_success have _ : Storable (Q ∨ □ WP _e { _P }) := inferInstance
  fail_if_success have _ : Storable (□ WP _e { _P } ∨ □ WP _e { Q }) (□ WP _e { _P }) := inferInstance
  trivial

theorem compose {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable ((P ∗ Q) -∗ ((P ∨ Q) ∧ (Q ∨ P))) H := inferInstance

example {P Q H K : iProp s} [Storable P H] [Storable Q K] :
    Storable (P ∧ Q) (H ∧ K) := inferInstance

/-- A single source can cover every witness before one is selected. -/
theorem families {P : Nat → iProp s} {H : iProp s} [∀ n, Storable (P n) H] :
    Storable ((∃ n : Nat, P n) ∗ □ ∀ n : Nat, P n) H := inferInstance

/-- The initializer has a contract for every allowed replacement. -/
theorem installFamily (E : CoPset) (N : Namespace) (R : iProp s) [Storable R R]
    (e : Nat → L.Expr) (P : Nat → iProp s) (first : Nat) :
    library w =>
      (∀ n : Nat, R ∗ □ WP (e n) { P n }) ⊢
        |={E}=> inv N (∃ n : Nat, R ∗ □ WP (e n) { P n }) := by
  wp_library
  apply inv_alloc_from
  iintro H
  iexists first
  iapply H

/-- The original linear resource is required again, even when changing the index. -/
theorem replaceFamily :
    library w => ∀ (N : Namespace) (R : iProp s) (e : Nat → L.Expr) (P : Nat → iProp s)
        (next : Nat),
      inv N (∃ n : Nat, R ∗ □ WP (e n) { P n }) ∗ □ WP (e next) { P next } ⊢
        |={⊤}=> ∃ n : Nat, □ WP (e n) { P n } := by
  wp_library
  intro N R e P next
  iintro ⟨#Hi,#Hnew⟩
  iinv Hi with ⟨%old,HR,#Hold⟩ Hclose
  fail_if_success
    imod Hclose $$ [] with _
    · iexists next
      iframe ∗ #
  imod Hclose $$ [HR] with _
  · iexists next
    iframe ∗ #
  imodintro
  iexists old
  iexact Hold

example :
    library w => ∀ (e : Nat → L.Expr) (P : Nat → iProp s),
      Storable (∀ n : Nat, □ WP (e n) { P n }) (∀ n : Nat, □ WP (e n) { P n }) := by
  wp_library
  intro e P
  exact inferInstance

theorem callback :
    library w => ∀ (x : M) (f : L.Expr) (Q : L.Val → iProp s),
      let P : iProp s := own γ x ∗ □ WP f { v => Q v }
      Storable P P := by
  wp_library
  intro x f Q
  fail_if_success have _ : Storable (own γ x ∗ □ WP f { v => Q v }) := inferInstance
  fail_if_success have _ : Storable (WP f { v => Q v }) (WP f { v => Q v }) := inferInstance
  exact inferInstanceAs (Storable (own γ x ∗ □ WP f { v => Q v })
    (own γ x ∗ □ WP f { v => Q v }))

/- Packing a particular witness does not permit a different callback on release. -/
example :
    library w => ∀ (x : Nat → M) (f : Nat → L.Expr) (Q : L.Val → iProp s),
      ∀ n, let P : iProp s := own γ (x n) ∗ □ WP (f n) { v => Q v }
           Storable P P := by
  wp_library
  intro x f Q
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

example :
    library (world p.code) => ∀ (P : PropS),
      isLock P ∗ locked ∗ P ⊢ WP (Expr.store 0) { emp } := by
  wp_library
  intro P
  iintro ⟨#HL,Ht,HP⟩
  fail_if_success wp_apply (release P) using [HP] as v Hv
  wp_apply (release P) using [Ht HP] as v Hv
  iexact Hv

variable [Ghost.InG resources Payload Memory] {tag : Nat}

example (code : p.code tag 0 = some (spin tag)) :
    library (world p.code) => ∀ f : Expr,
      isLock (payload dataWord f) ⊢ WP (withLock tag f) { emp } := by
  wp_library
  intro f
  iintro #HL
  have sealedProof := (letI : Canon.Hypotheses (world p.code) := .closed; invoke code f)
  fail_if_success wp_apply sealedProof using [] as v H
  wp_apply (invoke code f) using [] as v H
  iexact H
end

end Noel.Tests.Storage

/- Without a program environment a concrete machine cannot silently
choose the empty hypotheses, even for an entirely named predicate. -/
open Noel Noel.Carol Noel.Shared Noel.Cell Iris.BI
open scoped Noel.Carol.Local

/-- error: No program environment. Use `library w => …` for a reusable specification, `closed w => …` for a completed one, or supply `[c : Logic]`. -/
#guard_msgs (error, drop info) in
#check WP Expr.load { emp }

/- A binder on the result cannot reach back into an earlier premise. -/
section
variable {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World L A) (e : L.Expr) (P : A)

/-- error: No program environment. Use `library w => …` for a reusable specification, `closed w => …` for a completed one, or supply `[c : Logic]`. -/
#guard_msgs (error, drop info) in
#check (P ⊢ WP e { P }) → (library w => P ⊢ WP e { P })
end

example (_ρ : Code) : True := by
  letI : Model := singleWord
  letI : Program := ⟨_ρ⟩
  fail_if_success have _ := (inferInstance : Local.Logic)
  fail_if_success have _ := (inferInstance : Canon.Hypotheses (world _ρ))
  fail_if_success have _ : PropS := WP Expr.load { emp }
  fail_if_success have _ : PropS := Landin.ReturnsZero 0
  fail_if_success have _ := Landin.applyLoaded 0
  trivial
