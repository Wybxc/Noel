import Examples.Directory.Roles
import Noel.Carol.Storage
import Noel.Carol.Display

/-! One ownership predicate and one bank selection for both arity-zero
values and operations with an assertion argument. -/
namespace Noel.Tests.Ownership
open Registry Ghost Jingle.BI Jingle.Std Carol
open scoped Noel.Logic Carol.Local

/- Library signatures and proof states use the same notation. -/
/--
info: Noel.Ghost.own_update {s : Signature} {Role M : Type} [RA M] [InG s Role M] (γ : Name Role) {x y : M}
  (change : Changes x y) : own γ x ⊢ |==> own γ y
-/
#guard_msgs in
#check own_update

/--
info: Noel.inv_open {s : Signature} {E : CoPset} {N : Namespace} (sub : ↑N ⊆ E) (P : iProp s) :
  inv N P ⊢ |={E,E \ ↑N}=> P ∗ (P ={E \ ↑N,E}=∗ emp)
-/
#guard_msgs in
#check inv_open

/- A different ordering on the same carrier cannot use the BI display. -/
section
variable {s : Signature} (P Q : iProp s) (other : OrderOps (iProp s))
/-- info: P ⊢ₙ Q : Prop -/
#guard_msgs in
#check @OrderOps.entails (iProp s) other P Q
end

inductive Word
inductive Slot
inductive Extra

/-- Update a counter and keep the meaning of a named predicate. -/
noncomputable abbrev Counter : Signature where
  Op := Nat
  Arg _ := Unit
  Val D := Ledger ⊗ᵍ Agreement D
  alg _ := inferInstance
  emit n xs := ⟨RA.op (Heap.authority (entries 0 n)) (view n), Agreement.single (xs ())⟩

section Abstract
variable {s : Signature} [InG s Slot Counter] (k : Name Slot)
variable (P : iProp s) (i j : Nat)

theorem publish [Storable P] :
    (emp : iProp s) ⊢ |==> ∃ γ : Name Slot, own γ i (fun _ => P) :=
  own_alloc_with (g := Counter) s Slot i (fun _ => P) (fun xs =>
    ⟨Heap.full_valid (h := entries 0 i) (l := 0) (by simp [entries]), Agreement.single_ok (xs ())⟩)

/-- The old ownership proves its argument was representable. A client
changing the counter never supplies that evidence again. -/
theorem advance :
    own k i (fun _ => P) ⊢ |==> own k j (fun _ => P) := by
  refine own_update_with k ?_
  intro D encode frame hf
  have step := Heap.store_change (h := entries 0 i) (l := 0) (v := i)
    (by simp [entries]) j
  simp only [entries, Heap.Map.set_set] at step
  exact ⟨step frame.left hf.1, hf.2⟩

variable [InG s Word Ledger] (γ : Name Word)

/-- info: InG s Word Ledger : Type 1 -/
#guard_msgs in
#check InG s Word Ledger

open Lean Elab Tactic in
local elab "show_ownership" : tactic => withMainContext do
  logInfo (← getMainTarget)

/--
info:
∗Hword : own γ (view 1)
∗Hcounter : own k i fun x => P
⊢ |={⊤}=> own γ (view 1) ∗ own k j fun x => P
-/
#guard_msgs in
theorem framed :
    own γ (view 1) ∗ own k i (fun _ => P) ⊢
      |={⊤}=> own γ (view 1) ∗ own k j (fun _ => P) := by
  iintro ⟨Hword,Hcounter⟩
  show_ownership
  imod (advance k P i j) $$ Hcounter with Hcounter
  imodintro
  iframe

example [Storable P] :
    (emp : iProp s) ⊢ |={⊤}=> ∃ k : Name Slot, own k j (fun _ => P) := by
  iintro _
  imod (publish P 0) $$ [] with ⟨%k,H⟩
  · iempintro
  imod (advance k P 0 j) $$ H with H
  imodintro
  iexists k
  iexact H

end Abstract

noncomputable abbrev original := bank Word Ledger ⊕ᵍ bank Slot Counter
noncomputable abbrev extended := bank Extra Ledger ⊕ᵍ original

example (k : Name Slot) (P : iProp extended) (i j : Nat) :
    own k i (fun _ => P) ⊢ |==> own k j (fun _ => P) := advance k P i j

/-- Extension is on the left. The existing selection stays on the right. -/
example {s g : Signature} {R : Type} [p : InG s R g] :
    (inferInstance : InG (bank R Ledger ⊕ᵍ s) R g) = .right p := rfl

example {l r : Signature} :
    (inferInstance : InG (bank Word l ⊕ᵍ bank Word r) Word r) = .right .here := rfl

example {l r : Signature} : True := by
  fail_if_success have _ : InG (bank Word l ⊕ᵍ bank Word r) Word l := inferInstance
  letI : InG (bank Word l ⊕ᵍ bank Word r) Word l := .left .here
  have _ : InG (bank Word l ⊕ᵍ bank Word r) Word l := inferInstance
  trivial

end Noel.Tests.Ownership
