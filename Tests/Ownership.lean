import Examples.Shared.Memory
import Noel.Carol.Storage
import Noel.Carol.Display

/-! One ownership predicate and one bank selection for both arity-zero
values and operations with an assertion argument. -/
namespace Noel.Tests.Ownership
open Cell Ghost Iris.BI Iris.Std Carol
open scoped Noel.Logic Carol.Local

inductive Word
inductive Slot
inductive Extra

/-- Update a counter and keep the meaning of a named predicate. -/
abbrev Counter : Signature where
  Op := Nat
  Arg _ := Unit
  Val D := Memory ⊗ᵍ Agreement D
  alg _ := inferInstance
  emit n xs := ⟨Memory.both n, Agreement.single (xs ())⟩

section Abstract
variable {s : Signature} [InG s Slot Counter] (k : Name Slot)
variable (P : iProp s) (i j : Nat)

theorem publish [Storable P] :
    (emp : iProp s) ⊢ |==> ∃ γ : Name Slot, own γ i (fun _ => P) :=
  own_alloc_with (g := Counter) s Slot i (fun _ => P) (fun xs =>
    ⟨Memory.full_valid i, Agreement.single_ok (xs ())⟩)

/-- The old ownership proves its argument was representable. A client
changing the counter never supplies that evidence again. -/
theorem advance :
    own k i (fun _ => P) ⊢ |==> own k j (fun _ => P) := by
  refine own_update_with k ?_
  intro D encode frame hf
  exact ⟨Memory.replaceFull i j frame.left hf.1, hf.2⟩

variable [InG s Word Memory] (γ : Name Word)

/-- info: InG s Word Memory : Type 1 -/
#guard_msgs in
#check InG s Word Memory

open Lean Elab Tactic in
local elab "show_ownership" : tactic => withMainContext do
  logInfo (← getMainTarget)

/--
info:
∗Hword : own γ (Memory.fragment 1)
∗Hcounter : own k i fun x => P
⊢ |={⊤}=> own γ (Memory.fragment 1) ∗ own k j fun x => P
-/
#guard_msgs in
theorem framed :
    own γ (Memory.fragment 1) ∗ own k i (fun _ => P) ⊢
      |={⊤}=> own γ (Memory.fragment 1) ∗ own k j (fun _ => P) := by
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

abbrev original := bank Word Memory ⊕ᵍ bank Slot Counter
abbrev extended := bank Extra Memory ⊕ᵍ original

example (k : Name Slot) (P : iProp extended) (i j : Nat) :
    own k i (fun _ => P) ⊢ |==> own k j (fun _ => P) := advance k P i j

/-- Extension is on the left. The existing selection stays on the right. -/
example {s g : Signature} {R : Type} [p : InG s R g] :
    (inferInstance : InG (bank R Memory ⊕ᵍ s) R g) = .right p := rfl

example {l r : Signature} :
    (inferInstance : InG (bank Word l ⊕ᵍ bank Word r) Word r) = .right .here := rfl

example {l r : Signature} : True := by
  fail_if_success have _ : InG (bank Word l ⊕ᵍ bank Word r) Word l := inferInstance
  letI : InG (bank Word l ⊕ᵍ bank Word r) Word l := .left .here
  have _ : InG (bank Word l ⊕ᵍ bank Word r) Word l := inferInstance
  trivial

end Noel.Tests.Ownership
