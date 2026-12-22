import Examples.Cell
import Noel.Carol.Recursion

/-! Two clients race to remove a single job. The callback runs after the CAS
and may call the worker again. This proof sees only the public slot laws. -/
namespace Noel.Once
open Cell Iris.BI Iris.Std Carol
open scoped Carol.Local

open Lean in
run_cmd do
  for m in (← getEnv).header.moduleNames do
    for forbidden in #[`Examples.Once.Store, `Examples.Shared.Machine, `Noel.Vault.Resource,
        `Noel.Ghost.Bank] do
      if forbidden.isPrefixOf m then throwError "Slot client depends on {m}"

/-- Zero denotes an empty slot. The successful CAS returns the encoded
address. A callback result is also tagged so that zero always means empty. -/
def tryRun (f n : Nat) : Expr :=
  .seq (.cas (f + 1) 0) fun seen =>
    if seen = f + 1 then .seq (.call (seen - 1) n) fun v => .ret (v + 1)
    else .ret 0

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A] [Noel.Affine A]
variable {ρ : Code} {w : World (lang ρ) A}

/-- The winning consumer receives the named resource. The other receives
no linear resource. A name alone never suffices to call the job. -/
abbrev grant (names : A → A) : A := ∃ P, names P ∗ P

abbrev claimed (names : A → A) (f seen : Nat) : A :=
  if seen = f + 1 then grant names else emp

structure Slot (w : World (lang ρ) A) where
  Key : Type
  shared : Key → Nat → A
  names : Key → A → A
  agree : ∀ k P Q, names k P ∗ names k Q ⊢ ⌜P = Q⌝
  take : letI := Local.ofWorld w
         ∀ k f, shared k f ⊢ WP (Expr.cas (f + 1) 0) { seen => claimed (names k) f seen }

variable (b : Slot w)

abbrev outcome (k : b.Key) (n r : Nat) : A :=
  if r = 0 then emp else ⌜r = n + 1⌝ ∗ grant (b.names k)

/-- Agreement lets a client recover its own precondition from a successful
return without exposing the representation of that precondition. -/
theorem winner (k : b.Key) (P : A) (n r : Nat) (hr : r ≠ 0) :
    □ b.names k P ∗ outcome b k n r ⊢ ⌜r = n + 1⌝ ∗ P := by
  unfold outcome
  rw [ite_eq_right hr]
  iintro ⟨#Hn,%res,%Q,Hm,HQ⟩
  ihave %eq := b.agree k P Q $$ [$Hn $Hm]
  subst Q
  iframe
  ipureintro
  exact res

/-- Abstract over the job's private precondition. It is recovered by
agreement with the receipt obtained from the physical slot. -/
abbrev offer [ctx : Ambient w] (k : b.Key) (f : Nat) : A :=
  letI := ctx.context
  ∃ P, □ b.names k P ∗ □ ∀ n, { P } (f n) { v => ⌜v = n⌝ ∗ P }

/-- Neither component discloses its precondition to the caller. -/
theorem dispatch : uniform w => ∀ (k : b.Key) (f n : Nat),
    offer b k f ∗ grant (b.names k) ⊢ WP (f n) { v => ⌜v = n⌝ ∗ grant (b.names k) } := by
  wp_library
  intro k f n
  iintro ⟨⟨%P,#Hname,#Hjob⟩,%Q,Hreceipt,Hdata⟩
  ihave %eq := b.agree k P Q $$ [$Hname $Hreceipt]
  subst Q
  wp_apply Hjob using [Hdata] as v ⟨%hv,Hdata⟩
  isplitr [Hdata]
  · ipureintro
    exact hv
  iexists P
  iframe ∗ #

theorem tryRun_spec : uniform w => ∀ (k : b.Key) (f n : Nat),
    b.shared k f ∗ offer b k f ⊢ WP (tryRun f n) { r => outcome b k n r } := by
  wp_library
  intro k f n
  unfold tryRun
  iintro ⟨Hs,Hoffer⟩
  wp_apply (b.take k f) using [Hs] as seen H
  by_cases h : seen = f + 1
  · rw [ite_eq_left h,h,Nat.add_sub_cancel]
    isimp only [claimed, h, ite_true] at H
    wp_apply (dispatch b k f n) using [Hoffer H] as v ⟨%hv,Hgrant⟩
    wp_ret
    isimp only [outcome, Nat.succ_ne_zero, ite_false]
    iframe
    ipureintro
    exact congrArg Nat.succ hv
  · rw [ite_eq_right h]
    wp_ret
    isimp only [outcome, ite_true]
    iempintro

end Noel.Once
