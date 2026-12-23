import Examples.HeapLang.Once.Slot

/-! The worker and job are two closures sharing an environment of two
addresses. Winning the slot permits a physical read from the private cell.
The base job then calls the worker again on the already cleared slot. -/
namespace Noel.HeapLang.Once
open Jingle.BI Jingle.Std Carol
open scoped Carol.Local

inductive Request where
  | worker (x : Val)
  | job (x : Val)

def target (tag : Nat) (a d : Val) : Val := .closure tag (.node [a,d])

abbrev call (tag : Nat) (a d : Val) : Request → Expr
  | .worker x => .call (target (tag+1) a d) x
  | .job x => .call (target tag a d) x

private def increment : Val → Val
  | .nat n => .nat (n+1)
  | _ => .unit

def job (tag : Nat) (a d : Val) : Val → Expr
  | .nat (n+1) => .seq (call tag a d (.job (.nat n))) fun v => .ret (increment v)
  | x => .seq (.load d) fun _ => .seq (call tag a d (.worker x)) fun _ => .ret x

def body (tag : Nat) (a d : Val) : Request → Expr
  | .worker x => tryRun a (target tag a d) x
  | .job x => job tag a d x

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A] [Noel.BIAffine A]
variable {ρ : Code} {w : World (lang ρ) A} (b : Slot w) (k : b.Key)
variable (tag : Nat) (a d : Val) (P : A)

abbrev handle : A := □ b.shared k a (target tag a d) ∗ □ b.names k P

abbrev pre : Request → A
  | .worker _ => handle b k tag a d P
  | .job _ => handle b k tag a d P ∗ P

abbrev echo (x v : Val) : A := ⌜v = x⌝

abbrev post : Request → Val → A
  | .worker x => outcome b k (echo x)
  | .job x => fun v => ⌜v = x⌝ ∗ P

variable (read : closed w => P ⊢ WP (Expr.load d) { P })
include read

theorem checkBody [LogicFor w] (i : Request) :
    (□ ∀ j, { pre b k tag a d P j } (call tag a d j) { v => post b k P j v }) ∗
      pre b k tag a d P i ⊢ WP (body tag a d i) { v => post b k P i v } := by
  cases i with
  | worker x =>
    rw [pre,post,body]
    iintro ⟨#IH,#Hs,#Hname⟩
    iapply (tryRun_spec b echo k a (target tag a d) x)
    iframe #
    iexists P
    iframe #
    imodintro
    iintro %y HP
    wp_apply IH $$ %(Request.job y) using [HP] as v H
    iexact H
  | job x =>
    rw [pre,post,body]
    iintro ⟨#IH,⟨#Hs,#Hname⟩,HP⟩
    cases x
    case nat n =>
      cases n
      case succ n =>
        unfold job
        wp_apply IH $$ %(Request.job (.nat n)) using [HP] as v ⟨%hv,HP⟩
        subst v
        wp_ret
        iframe
        ipureintro
        rfl
      case zero =>
        unfold job
        wp_apply read using [HP] as r HP
        wp_apply IH $$ %(Request.worker 0) using [] as z _
        wp_ret
        iframe
        ipureintro
        rfl
    all_goals
      unfold job
      wp_apply read using [HP] as r HP
      wp_apply IH $$ %(Request.worker _) using [] as z _
      wp_ret
      iframe
      ipureintro
      rfl

theorem worker (steps : ∀ i, (lang ρ).PureStep (call tag a d i) (body tag a d i)) (x : Val) :
    closed w => handle b k tag a d P ⊢
      WP (call tag a d (.worker x)) { r => outcome b k (echo x) r } :=
  recursive_spec w ⊤ (call tag a d) (body tag a d) (pre b k tag a d P) (post b k P)
    steps (checkBody b k tag a d P read) (.worker x)

end Noel.HeapLang.Once
