import Examples.Counter.Protocol

/-! A detached child and the main thread each increment the same word.
The main result describes its own successful CAS, with no implicit join. -/
namespace Noel.Shared.Counter
open Cell Iris.Std Iris.BI Noel.Carol
open scoped Noel.Carol.Local

def race (tag : Nat) : Expr :=
  .seq (.fork (.call tag 0)) fun _ => .call tag 0

section
variable [p : Program] {tag : Nat}

theorem child (code : p.code tag 0 = some (loop tag)) :
    shared ∗ ticket true ⊢ WP (Expr.fork (.call tag 0)) { v => ⌜v = 0⌝ } := by
  iintro ⟨#Hs,Ht⟩
  iapply (spawn (.call tag 0))
  wp_apply (worker true code) using [Ht] as v _
  iempintro

theorem parallel (code : p.code tag 0 = some (loop tag)) :
    shared ∗ ticket true ∗ ticket false ⊢
      WP (race tag) { v => ⌜1 ≤ v ∧ v ≤ 2⌝ } := by
  unfold race
  iintro ⟨#Hs,Ht,Hf⟩
  wp_apply (child code) using [Ht] as z _
  wp_apply (worker false code) using [Hf] as v ⟨%h,_⟩
  ipureintro
  exact h

def initial : User :=
  RA.op (frag .word 0) (RA.op
    (RA.op (auth (.worker false) 0) (auth (.worker true) 0))
    (RA.op (frag (.worker true) 0) (frag (.worker false) 0)))

omit p in
theorem valid : RA.valid (RA.op (auth .word 0) initial) := by
  intro i
  cases i with
  | word => exact ⟨0,Or.inr rfl,Or.inr rfl⟩
  | worker b => cases b <;> exact ⟨0,Or.inr rfl,Or.inr rfl⟩
  | _ => exact ⟨0,Or.inl rfl,Or.inl rfl⟩

omit p in
theorem splitInitial :
    V.own initial ⊢ pt 0 ∗ bits 0 0 ∗ ticket true ∗ ticket false :=
  Complete.trans (splitOwn _ _) (Noel.BI.sep_right (Complete.trans (splitOwn _ _)
    (Noel.BI.sep_mono (splitOwn _ _) (splitOwn _ _))))

theorem run (code : p.code tag 0 = some (loop tag)) :
    V.own initial ⊢ WP (race tag) { v => ⌜1 ≤ v ∧ v ≤ 2⌝ } := by
  iintro H
  icases splitInitial $$ H with ⟨Hp,Hb,Ht,Hf⟩
  iapply fupd_wp
  imod make $$ [Hp Hb] with Hs
  · iframe
  imodintro
  iapply (parallel code)
  iframe

end

def table (tag : Nat) : Code :=
  fun f x => if f = tag ∧ x = 0 then some (loop tag) else none

theorem linked (tag : Nat) :
    (lang (table tag)).Safe (race tag) 0 (fun v => 1 ≤ v ∧ v ≤ 2) :=
  letI : Program := ⟨table tag⟩
  safe initial valid (run (tag := tag) (by
    change table tag tag 0 = _
    simp [table]))

end Noel.Shared.Counter
