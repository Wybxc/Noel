import Examples.Counter.Protocol

/-! A detached child and the main thread each increment the same word.
The main result describes its own successful CAS, with no implicit join. -/
namespace Noel.Shared.Counter
open Cell Ghost Iris.Std Iris.BI Noel.Carol
open scoped Noel.Carol.Local Noel.Logic

def race (tag : Nat) : Expr :=
  .seq (.fork (.call tag 0)) fun _ => .call tag 0

section
variable [m : Model] [InG resources Contribution Memory] [p : Program] {tag : Nat}

theorem child (code : p.code tag 0 = some (loop tag)) :
    closed (world p.code) =>
      shared ∗ ticket true ⊢ WP (Expr.fork (.call tag 0)) { v => ⌜v = 0⌝ } := by
  wp_library
  iintro ⟨#Hs,Ht⟩
  iapply (spawn (.call tag 0))
  wp_apply (worker true code) using [Ht] as v _
  iempintro

theorem parallel (code : p.code tag 0 = some (loop tag)) :
    closed (world p.code) =>
      shared ∗ ticket true ∗ ticket false ⊢
        WP (race tag) { v => ⌜1 ≤ v ∧ v ≤ 2⌝ } := by
  wp_library
  unfold race
  iintro ⟨#Hs,Ht,Hf⟩
  wp_apply (child code) using [Ht] as z _
  wp_apply (worker false code) using [Hf] as v ⟨%h,_⟩
  ipureintro
  exact h

def contribution (i : Bool) : User := component (workerName i) (Memory.both 0)
def initial : User := RA.op (wordView 0) (RA.op (contribution true) (contribution false))

omit p in
theorem splitInitial :
    Vault.userOwn (s := resources) initial ⊢ pt 0 ∗ bits 0 0 ∗ ticket true ∗ ticket false := by
  have divide (i : Bool) : Vault.userOwn (s := resources) (contribution i) ⊢ part i 0 ∗ ticket i := by
    unfold contribution
    rw [← own_plain]
    change own (s := resources) (workerName i) (Memory.both 0) ⊢ₙ
      own (workerName i) (Memory.owner 0) ∗ₙ own (workerName i) (Memory.fragment 0)
    rw [own_op]
    exact Complete.refl
  have split : Vault.userOwn (s := resources) initial ⊢ pt 0 ∗ (part true 0 ∗ ticket true) ∗ (part false 0 ∗ ticket false) := by
    rw [show pt 0 = Vault.userOwn (s := resources) (wordView 0) from own_plain wordName (Memory.fragment 0)]
    exact Complete.trans (splitOwn _ _) (Noel.BI.sep_right (Complete.trans (splitOwn _ _)
      (Noel.BI.sep_mono (divide true) (divide false))))
  iintro H
  icases split $$ H with ⟨Hp,⟨Hb,Ht⟩,Ha,Hf⟩
  iunfold bits
  iframe

theorem run (code : p.code tag 0 = some (loop tag)) :
    closed (world p.code) =>
      Vault.userOwn (s := resources) initial ⊢ WP (race tag) { v => ⌜1 ≤ v ∧ v ≤ 2⌝ } := by
  wp_library
  iintro H
  icases splitInitial $$ H with ⟨Hp,Hb,Ht,Hf⟩
  imod make $$ [Hp Hb] with Hs
  · iframe
  iapply (parallel code)
  iframe

end

def table (tag : Nat) : Code :=
  fun f x => if f = tag ∧ x = 0 then some (loop tag) else none

/-- A counter needs just the word bank and a bank of worker contributions. -/
local instance layout : Model where
  layout := bank Word Memory ⊕ᵍ bank Contribution Memory

theorem valid : RA.valid (RA.op (authority 0) initial) := by
  let a := Bank.single 0 (Memory.owner 0)
  let b := Bank.single 0 (Memory.fragment 0)
  let x := Bank.single 1 (Memory.both 0)
  let y := Bank.single 0 (Memory.both 0)
  change RA.valid (RA.op a (RA.op b (RA.op RA.unit RA.unit))) ∧
    RA.valid (RA.op RA.unit (RA.op RA.unit (RA.op x y)))
  repeat first | erw [RA.unit_r] | erw [unit_left]
  constructor
  · rw [← Bank.single_op, Bank.single_valid]
    exact Memory.full_valid 0
  · have vy : RA.valid y := (Bank.single_valid _ _).mpr (Memory.full_valid 0)
    apply (Bank.join_at vy).mpr
    exact Memory.full_valid 0

theorem linked (tag : Nat) :
    (lang (table tag)).Safe (race tag) 0 (fun v => 1 ≤ v ∧ v ≤ 2) :=
  letI : Program := ⟨table tag⟩
  safe initial valid (run (tag := tag) (by
    change table tag tag 0 = _
    simp [table]))

end Noel.Shared.Counter
