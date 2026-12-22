import Examples.Lock
import Examples.Recursion

/-! Compose higher-order storage, a completed recursive specification and
a fork. The callback theorem is the only dependency on the callback code. -/
namespace Noel.Shared.LinkedLock
open Cell Ghost SpinLock LockClient Iris.Std Iris.BI Noel.Carol
open scoped Noel.Carol.Local

section
variable [m : Model] [InG resources Ticket Memory] [InG resources Payload Memory]
variable [p : Program] {tag : Nat}

def race (tag : Nat) (f : Expr) : Expr :=
  .seq (.fork (withLock tag f)) fun _ => withLock tag f

theorem child (f : Expr) (code : p.code tag 0 = some (spin tag)) :
    closed (world p.code) =>
      isLock (payload dataWord f) ⊢ WP (Expr.fork (withLock tag f)) { v => ⌜v = 0⌝ } := by
  wp_library
  exact Complete.trans (invoke code f) (spawn (withLock tag f))

theorem parallel (f : Expr) (code : p.code tag 0 = some (spin tag)) :
    closed (world p.code) => isLock (payload dataWord f) ⊢ WP (race tag f) { ⌜True⌝ } := by
  wp_library
  unfold race
  iintro #HL
  wp_apply (child f code) using [] as v _
  wp_apply (invoke code f) using [] as w _
  ipureintro
  trivial

def initial : User := RA.op (wordView 0)
  (RA.op (component ticketName (Memory.fragment 1)) (component payloadName (Memory.fragment 1)))

theorem run (f : Expr) (code : p.code tag 0 = some (spin tag)) :
    closed (world p.code) =>
      (dataWord ⊢ WP f { dataWord }) →
      Vault.userOwn (s := resources) initial ⊢ WP (race tag f) { ⌜True⌝ } := by
  wp_library
  intro callback
  have split : Vault.userOwn (s := resources) initial ⊢ pt 0 ∗ locked ∗ dataWord := by
    simp only [pt, locked, dataWord, own_plain]
    exact Complete.trans (splitOwn _ _) (Noel.BI.sep_right (splitOwn _ _))
  have pack : dataWord ⊢ payload dataWord f := by
    iintro Hd
    iunfold payload
    iframe
    imodintro
    iintro H
    iapply callback
    iexact H
  iintro H
  icases split $$ H with ⟨Hp,Ht,Hd⟩
  ihave Hc := pack $$ Hd
  imod (register f) $$ [Hp Ht Hc] with HL
  · iframe
  iapply (parallel f code)
  iexact HL

end

/-- The lock lives at tag zero. The callback lives at tag one and performs
an increment after each recursive call. -/
def table : Code
  | 0, 0 => some (spin 0)
  | 1, n => some (countdown 1 n)
  | _, _ => none

/-- This linker chooses three independent banks. No worker component is present. -/
local instance layout : Model where
  layout := bank Word Memory ⊕ᵍ bank Ticket Memory ⊕ᵍ bank Payload Memory

local instance : Program := ⟨table⟩

theorem valid : RA.valid (RA.op (authority 0) initial) := by
  let a := Bank.single 0 (Memory.owner 0)
  let b := Bank.single 0 (Memory.fragment 0)
  let x := Bank.single 0 (Memory.fragment 1)
  change RA.valid (RA.op a (RA.op b (RA.op RA.unit RA.unit))) ∧
    RA.valid (RA.op RA.unit (RA.op RA.unit (RA.op x RA.unit))) ∧
    RA.valid (RA.op RA.unit (RA.op RA.unit (RA.op RA.unit x)))
  repeat first | erw [RA.unit_r] | erw [unit_left]
  have hv : RA.valid x := (Bank.single_valid _ _).mpr ⟨1, Or.inl rfl, Or.inr rfl⟩
  exact ⟨by rw [← Bank.single_op, Bank.single_valid]; exact Memory.full_valid 0, hv, hv⟩

theorem callback (n : Nat) :
    closed (world table) => dataWord ⊢ WP (Expr.call 1 n) { dataWord } := by
  wp_library
  iintro Hd
  wp_apply (nonTail (world table) 1 dataWord (fun _ => rfl) n) using [Hd] as y ⟨_,Hd⟩
  iexact Hd

theorem linked (n : Nat) :
    (lang table).Safe (race 0 (.call 1 n)) 0 (fun _ => True) :=
  safe initial valid (run _ rfl (callback n))

end Noel.Shared.LinkedLock
