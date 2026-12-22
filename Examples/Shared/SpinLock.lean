import Examples.Shared.Machine

/-! A generic spin lock over the one-word machine. Sharing chooses a payload
once. Neither acquiring nor releasing requires a representation argument. -/
namespace Noel.Shared.SpinLock
open Cell Iris.Std Iris.BI Noel.Carol Noel.Canon

def ns : Namespace := nroot.@(10 : Nat)
abbrev locked : PropS := V.own (frag .ticket 1)

def body (c : Vault.Formula User) : Vault.Formula User :=
  .disj (.sep (ptCode 0) (.sep (.own (frag .ticket 1)) c)) (ptCode 1)

abbrev isLock (P : PropS) : PropS :=
  iprop(□ V.withCode P (fun c => V.token ns (body c)))

variable {ρ : Code} (P : PropS)

/-- Register a preallocated free word. The unique ticket starts inside. -/
theorem make [pack : V.Storable P] :
    pt 0 ∗ locked ∗ P ⊢ |={⊤}=> isLock P := by
  have put : P ⊢ ∃ c, V.codec P c ∗ V.denote c := pack.pack
  iintro ⟨Hw,Ht,HP⟩
  icases put $$ HP with ⟨%c,Hc,Hd⟩
  have install : pt 0 ∗ locked ∗ V.denote c ⊢ |={⊤}=> □ V.token ns (body c) :=
    Complete.trans BI.or_intro_l
      (S.install (Vault.store_valid User) ⊤ ns (body c))
  imod install $$ [Hw Ht Hd] with #Hi
  · iframe
  imodintro
  icases Hc with #HC
  imodintro
  iexists c
  iframe #

abbrev acquired (seen : Nat) : PropS :=
  if seen = 0 then iprop(locked ∗ P) else iprop(emp)

/-- Only the successful branch takes the key and decodes the contents.
The failed branch leaves the entire invariant in place. -/
theorem takeStep (c : Vault.Formula User) (E : CoPset)
    (yes : pt 0 ⊢ WP[world ρ,E] (Expr.cas 0 1) {{ r, ⌜r = 0⌝ ∗ pt 1 }})
    (no : pt 1 ⊢ WP[world ρ,E] (Expr.cas 0 1) {{ r, ⌜r = 1⌝ ∗ pt 1 }}) :
    V.denote (body c) ∗ V.codec P c ⊢
      WP[world ρ,E] (Expr.cas 0 1) {{ r, V.denote (body c) ∗ acquired P r }} := by
  sorry -- GAP L1

theorem tryAcquire : isLock P ⊢ WP[world ρ] (Expr.cas 0 1) {{ acquired P }} := by
  iintro #HL
  icases HL with ⟨%c,HC,Hi⟩
  iapply (openAtomic ns (body c) (casAtomic 0 1) (V.codec P c) (acquired P)
    (takeStep P c _ (cas 0 0 1) (cas 1 0 1)))
  iframe

def spin (tag : Nat) : Expr :=
  .seq (.cas 0 1) fun v => if v = 0 then .ret 0 else .call tag 0

theorem spinBody (tag : Nat) (σ : Stage (world ρ)) :
    (□ ∀ _u : Unit, SPEC[σ] { isLock P } (Expr.call tag 0) {{ _, locked ∗ P }}) ∗ isLock P ⊢
      WP[σ] (spin tag) {{ _, locked ∗ P }} := by
  have probe : isLock P ⊢ WP[σ] (Expr.cas 0 1) {{ acquired P }} :=
    Complete.trans (tryAcquire P) σ.known
  unfold spin
  iintro ⟨#IH,#HL⟩
  wp_apply probe using [] as v Hv
  by_cases h : v = 0
  · rw [if_pos h]
    wp_ret
    isimp only [acquired, if_pos h] at Hv
    iexact Hv
  · rw [if_neg h]
    iapply IH $$ %()
    iframe #

theorem acquire {tag : Nat} (code : ρ tag 0 = some (spin tag)) :
    isLock P ⊢ WP[world ρ] (Expr.call tag 0) {{ _, locked ∗ P }} :=
  recursive (world ρ) ⊤ (fun _ : Unit => .call tag 0) (fun _ => spin tag)
    (fun _ => isLock P) (fun _ _ => iprop(locked ∗ P)) (fun _ => entry code)
    (fun σ _ => spinBody P tag σ) ()

/-- The free branch contradicts exclusive ticket ownership. In the held
branch, encode P and put both the ticket and the payload back. -/
theorem putStep (c : Vault.Formula User) (E : CoPset)
    (store : pt 1 ⊢ WP[world ρ,E] (Expr.store 0) {{ r, ⌜r = 0⌝ ∗ pt 0 }}) :
    V.denote (body c) ∗ (V.codec P c ∗ locked ∗ P) ⊢
      WP[world ρ,E] (Expr.store 0) {{ _, V.denote (body c) ∗ emp }} := by
  sorry -- GAP L2

theorem release :
    isLock P ∗ locked ∗ P ⊢ WP[world ρ] (Expr.store 0) {{ _, emp }} := by
  iintro ⟨#HL,Ht,HP⟩
  icases HL with ⟨%c,HC,Hi⟩
  iapply (openAtomic ns (body c) (storeAtomic 0) iprop(V.codec P c ∗ locked ∗ P)
    (fun _ => iprop(emp)) (putStep P c _ (write 1 0)))
  iframe

end Noel.Shared.SpinLock
