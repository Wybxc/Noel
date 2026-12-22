import Examples.Once.Slot

/-! A worker and a reentrant job form one recursive group. Only the
entry code is fixed here. The slot implementation is still abstract. -/
namespace Noel.Once
open Cell Iris.BI Iris.Std Carol
open scoped Carol.Local

inductive Request where
  | worker (n : Nat)
  | job (n : Nat)

/-- The two addresses are distinct, even for a job at address zero. -/
abbrev call (f : Nat) : Request → Expr
  | .worker n => .call (f + 1) n
  | .job n => .call f n

def body (f : Nat) : Request → Expr
  | .worker n => tryRun f n
  | .job 0 => .seq (call f (.worker 0)) fun _ => .ret 0
  | .job (n + 1) => .seq (call f (.job n)) fun v => .ret (v + 1)

def table (f : Nat) : Code := fun a n =>
  if a = f then some (body f (.job n)) else
  if a = f + 1 then some (body f (.worker n)) else none

theorem enter (f : Nat) (i : Request) :
    (lang (table f)).PureStep (call f i) (body f i) := by
  cases i <;> apply entry <;> simp [table]

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A] [Noel.Affine A]
variable {ρ : Code} {w : World (lang ρ) A} (b : Slot w) (k : b.Key) (f : Nat) (P : A)

abbrev handle : A := □ b.shared k f ∗ □ b.names k P

abbrev pre : Request → A
  | .worker _ => handle b k f P
  | .job _ => handle b k f P ∗ P

abbrev post : Request → Nat → A
  | .worker n => outcome b k n
  | .job n => fun v => ⌜v = n⌝ ∗ P

theorem checkBody : uniform w => ∀ i : Request,
    (□ ∀ j, { pre b k f P j } (call f j) { v => post b k P j v }) ∗ pre b k f P i ⊢
      WP (body f i) { v => post b k P i v } := by
  wp_library
  intro i
  cases i with
  | worker n =>
    rw [pre,post,body]
    iintro ⟨#IH,#Hs,#Hname⟩
    iapply (tryRun_spec b k f n)
    iframe #
    iexists P
    iframe #
    imodintro
    iintro %x HP
    iapply IH $$ %(Request.job x)
    isimp only [pre,handle]
    iframe ∗ #
  | job n =>
    rw [pre,post]
    iintro ⟨#IH,⟨#Hs,#Hname⟩,HP⟩
    cases n with
    | zero =>
      rw [body]
      ihave Hstep := IH $$ %(Request.worker 0)
      isimp only [pre,post,handle] at Hstep
      wp_apply Hstep using [] as r _
      wp_ret
      isimp only
      iframe
    | succ n =>
      rw [body]
      ihave Hstep := IH $$ %(Request.job n)
      isimp only [pre,post,handle] at Hstep
      wp_apply Hstep using [HP] as v ⟨%hv,HP⟩
      wp_ret
      isimp only
      iframe
      ipureintro
      exact congrArg Nat.succ hv

/-- A client can recover the linear resource on success. Empty returns
zero and carries no grant. The group hypothesis has been discharged. -/
theorem worker {f : Nat} {w : World (lang (table f)) A} (s : Slot w)
    (key : s.Key) (R : A) (n : Nat) :
    letI := Local.ofWorld w
    handle s key f R ⊢ WP ((f + 1) n) { r => outcome s key n r } :=
  recursive_spec w ⊤ (call f) (body f) (pre s key f R) (post s key R)
    (enter f) (checkBody s key f R) (.worker n)

end Noel.Once
