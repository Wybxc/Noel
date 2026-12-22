import Examples.Shared.Machine

/-! A generic spin lock over the one-word machine. Sharing chooses a payload
once. Neither acquiring nor releasing requires a representation argument. -/
namespace Noel.Shared.SpinLock
open Cell Ghost Iris.Std Iris.BI Noel.Carol Noel.Canon
open scoped Noel.Logic Noel.Carol.Local

def ns : Namespace := nroot.@(10 : Nat)
inductive Ticket
def ticketName : Name Ticket := ⟨0⟩

variable [m : Model] [tickets : InG resources Ticket Memory]

abbrev locked : PropS := own ticketName (Memory.fragment 1)

abbrev free (P : PropS) : PropS := pt 0 ∗ locked ∗ P
abbrev body (P : PropS) : PropS := free P ∨ pt 1
abbrev isLock (P : PropS) : PropS := inv ns (body P)

variable (P : PropS)

/-- The initial free state supplies both the ticket and the protected P. -/
theorem make [Storable P P] :
    pt 0 ∗ locked ∗ P ⊢ |={⊤}=> isLock P :=
  inv_alloc_from ⊤ ns (body P) (H := free P) Noel.BI.or_intro_l

abbrev acquired (seen : Nat) : PropS :=
  if seen = 0 then (locked ∗ P) else emp

variable [p : Program]

theorem takeStep (E : CoPset) :
    body P ∗ emp ⊢ WP (Expr.cas 0 1) @ E { r => body P ∗ acquired P r } := by
  iintro ⟨H,_⟩
  icases H with (⟨Hw,Ht,HP⟩ | Hw)
  · wp_apply (cas 0 0 1) using [Hw] as v ⟨%eq,Hw⟩
    subst v
    isimp only [ite_true] at Hw
    isimp only [acquired,ite_true]
    isplitl [Hw]
    · iright
      iexact Hw
    iframe
  · wp_apply (cas 1 0 1) using [Hw] as v ⟨%eq,Hw⟩
    subst v
    isimp only [Nat.one_ne_zero,ite_false] at Hw
    isimp only [acquired,Nat.one_ne_zero,ite_false]
    isplitr []
    · iright
      iexact Hw
    iempintro

theorem tryAcquire : isLock P ⊢ WP (Expr.cas 0 1) { v => acquired P v } := by
  iintro #HL
  iapply (wp_inv (world p.code) (N := ns) CoPset.subseteq_top
    (body P) (casAtomic 0 1) emp (acquired P) (takeStep P _))
  iframe #
  all_goals iempintro

def spin (tag : Nat) : Expr :=
  .seq (.cas 0 1) fun v => if v = 0 then .ret 0 else .call tag 0

theorem spinBody (tag : Nat) : uniform =>
    (□ { isLock P } (tag 0) { locked ∗ P }) ∗ isLock P ⊢
      WP (spin tag) { locked ∗ P } := by
  wp_library
  unfold spin
  iintro ⟨#IH,#HL⟩
  wp_apply (tryAcquire P) using [] as v Hv
  by_cases h : v = 0
  · rw [ite_eq_left h]
    wp_ret
    isimp only [acquired, ite_eq_left h] at Hv
    iexact Hv
  · rw [ite_eq_right h]
    iapply IH
    iframe #

theorem acquire {tag : Nat} (code : p.code tag 0 = some (spin tag)) :
    isLock P ⊢ WP (tag 0) { locked ∗ P } :=
  loop_spec (world p.code) ⊤ (.call tag 0) (spin tag) (isLock P)
    (fun _ => locked ∗ P) (entry code) (spinBody P tag)

/-- The holder's ticket rules out a second ticket in the free state. -/
theorem putStep (E : CoPset) :
    body P ∗ locked ∗ P ⊢ WP (Expr.store 0) @ E { body P ∗ emp } := by
  iintro ⟨H,Ht,HP⟩
  icases H with (⟨_,Ht',_⟩ | Hw)
  · ihave %bad := Memory.exclusive ticketName 1 1 $$ [$Ht $Ht']
    exact bad.elim
  · wp_apply (write 1 0) using [Hw] as v ⟨_,Hw⟩
    isplitr []
    · ileft
      iunfold free
      iframe
    iempintro

theorem release :
    isLock P ∗ locked ∗ P ⊢ WP (Expr.store 0) { emp } :=
  wp_inv (world p.code) (N := ns) CoPset.subseteq_top
    (body P) (storeAtomic 0) (locked ∗ P) (fun _ => emp) (putStep P _)

end Noel.Shared.SpinLock
