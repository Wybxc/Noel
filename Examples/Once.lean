import Examples.Once.Client
import Examples.Once.Store

/-! A closed race between two consumers of one reentrant job. The
physical input consists of just a filled slot. Both ghost names are fresh. -/
namespace Noel.Once
open Cell Shared Store Ghost Iris.BI Iris.Std Carol
open scoped Carol.Local Noel.Logic

def race (f n : Nat) : Expr :=
  .seq (.fork (call f (.worker n))) fun _ => call f (.worker n)

abbrev task (g : Name Job) : D := .base (Bank.single g.index (Memory.fragment 1))

/-- The named task is exclusive. Two nonzero outcomes at this key would
each return that same task, contradicting the bank's resource law. -/
theorem atMostOne (ρ : Code) (g : Name Job) (k : Name Key)
    (Φ Ψ : Nat → PropS) (r s : Nat) :
    □ Vault.Named.names backend k (backend.meaning (task g)) ∗
      outcome (slot ρ) k Φ r ∗ outcome (slot ρ) k Ψ s ⊢ ⌜r = 0 ∨ s = 0⌝ := by
  iintro ⟨#Hname,Hr,Hs⟩
  cases r with
  | zero => ipureintro; exact Or.inl rfl
  | succ r =>
    cases s with
    | zero => ipureintro; exact Or.inr rfl
    | succ s =>
      icases winner (slot ρ) k (backend.meaning (task g)) Φ r $$ [$Hname $Hr] with ⟨_,Ha⟩
      icases winner (slot ρ) k (backend.meaning (task g)) Ψ s $$ [$Hname $Hs] with ⟨_,Hb⟩
      have exclusive : backend.meaning (task g) ∗ backend.meaning (task g) ⊢ ⌜False⌝ :=
        Memory.exclusive g 1 1
      ihave %bad := exclusive $$ [$Ha $Hb]
      exact bad.elim

theorem freshJob :
    (emp : PropS) ⊢ |={⊤}=> ∃ g : Name Job, backend.meaning (task g) := by
  have valid : RA.valid (Memory.fragment 1) := ⟨1,Or.inl rfl,Or.inr rfl⟩
  refine Complete.trans (own_alloc User Job _ valid 0)
    (Complete.trans (BasicUpdate.mono (Noel.BI.some_elim fun g => ?_)) basic_to_shift)
  exact Complete.trans Noel.BI.and_elim_r (Noel.BI.some_intro (F := fun i => backend.meaning (task i)) g)

theorem freshName (g : Name Job) :
    (emp : PropS) ⊢ |={⊤}=> ∃ k : Name Key, announce k (task g) :=
  Complete.trans (publish User Key (task g)) basic_to_shift

theorem child (f n : Nat) (k : Name Key) (P : PropS) :
    letI : Program := ⟨table f⟩
    handle (slot (table f)) k f P ⊢
      WP (Expr.fork (call f (.worker n))) { v => ⌜v = 0⌝ } := by
  letI : Program := ⟨table f⟩
  iintro ⟨#Hs,#Hk⟩
  iapply (spawn (call f (.worker n)))
  wp_apply (worker (slot (table f)) k P n) using [] as r _
  iempintro

/-- The same handle can be given to both threads. Only a successful
worker can return the exclusive resource. -/
theorem parallel (f n : Nat) (k : Name Key) (P : PropS) :
    letI : Program := ⟨table f⟩
    handle (slot (table f)) k f P ⊢ WP (race f n) { r => outcome (slot (table f)) k (echo n) r } := by
  letI : Program := ⟨table f⟩
  unfold race
  iintro ⟨#Hs,#Hk⟩
  wp_apply (child f n k P) using [] as z _
  wp_apply (worker (slot (table f)) k P n) using [] as r H
  iexact H

theorem run (f n : Nat) :
    letI : Program := ⟨table f⟩
    pt (f+1) ⊢ WP (race f n) { r => ⌜r = 0 ∨ r = n+1⌝ } := by
  letI : Program := ⟨table f⟩
  iintro Hw
  iapply wp_update
  imod freshJob $$ [] with ⟨%g,Hd⟩
  · iempintro
  imod (freshName g) $$ [] with ⟨%k,Hk⟩
  · iempintro
  imod (Store.install k f (task g)) $$ [Hw Hk Hd] with ⟨#Hs,#Hk⟩
  · iframe
  imodintro
  wp_apply (parallel f n k (backend.meaning (task g))) using [] as r H
  cases r with
  | zero =>
    ipureintro
    exact Or.inl rfl
  | succ r =>
    isimp only [outcome,echo] at H
    icases H with ⟨%eq,_⟩
    ipureintro
    exact Or.inr (congrArg Nat.succ eq)

/-- Physical safety of the entire pool. The result belongs to the main thread. -/
theorem linked (f n : Nat) :
    (lang (table f)).Safe (race f n) (f+1) (fun r => r = 0 ∨ r = n+1) :=
  safe (wordView (f+1)) (initWord (f+1)) (run f n)

end Noel.Once
