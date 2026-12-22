import Examples.Lock
import Examples.Recursion

/-! Compose higher-order storage, a completed recursive specification and
a fork. The callback theorem is the only dependency on the callback code. -/
namespace Noel.Shared.LinkedLock
open Cell SpinLock LockClient Iris.Std Iris.BI Noel.Carol
open scoped Noel.Carol.Local

section
variable [p : Program] {tag : Nat}

def race (tag : Nat) (f : Expr) : Expr :=
  .seq (.fork (withLock tag f)) fun _ => withLock tag f

theorem child (f : Expr) (code : p.code tag 0 = some (spin tag)) :
    isLock (content f) ⊢ WP (Expr.fork (withLock tag f)) { v => ⌜v = 0⌝ } :=
  Complete.trans (invoke f code) (spawn (withLock tag f))

theorem parallel (f : Expr) (code : p.code tag 0 = some (spin tag)) :
    isLock (content f) ⊢ WP (race tag f) { ⌜True⌝ } := by
  unfold race
  iintro #HL
  wp_apply (child f code) using [] as v _
  wp_apply (invoke f code) using [] as w _
  ipureintro
  trivial

def initial : User := RA.op (frag .word 0) (RA.op (frag .ticket 1) (frag .payload 1))

omit p in
theorem valid : RA.valid (RA.op (auth .word 0) initial) := by
  intro i
  cases i with
  | word => exact ⟨0,Or.inr rfl,Or.inr rfl⟩
  | worker _ => exact ⟨0,Or.inl rfl,Or.inl rfl⟩
  | _ => exact ⟨1,Or.inl rfl,Or.inr rfl⟩

theorem run (f : Expr) (code : p.code tag 0 = some (spin tag))
    (callback : dataWord ⊢ WP f { dataWord }) :
    V.own initial ⊢ WP (race tag f) { ⌜True⌝ } := by
  have split : V.own initial ⊢ pt 0 ∗ locked ∗ dataWord :=
    Complete.trans (splitOwn _ _) (Noel.BI.sep_right (splitOwn _ _))
  have pack : dataWord ⊢ content f := by
    iintro Hd
    iunfold content
    iunfold contentAt
    iframe
    imodintro
    iintro H
    iapply callback
    iexact H
  iintro H
  icases split $$ H with ⟨Hp,Ht,Hd⟩
  ihave Hc := pack $$ Hd
  iapply fupd_wp
  imod (register f) $$ [Hp Ht Hc] with HL
  · iframe
  imodintro
  iapply (parallel f code)
  iexact HL

end

/-- The lock lives at tag zero. The callback lives at tag one and performs
an increment after each recursive call. -/
def table : Code
  | 0, 0 => some (spin 0)
  | 1, 0 => some (.ret 0)
  | 1, n+1 => some (.seq (.call 1 n) Cell.increment)
  | _, _ => none

local instance : Program := ⟨table⟩

theorem callback (n : Nat) :
    dataWord ⊢ WP (Expr.call 1 n) { dataWord } := by
  iintro Hd
  wp_apply (nonTail (world table) 1 dataWord rfl (fun _ => rfl) n) using [Hd] as y ⟨_,Hd⟩
  iexact Hd

theorem linked (n : Nat) :
    (lang table).Safe (race 0 (.call 1 n)) 0 (fun _ => True) :=
  safe initial valid (run _ rfl (callback n))

end Noel.Shared.LinkedLock
