import Examples.HeapLang.Atomic.Interface
import Noel.HeapLang.Tactics

/-! One client runs sequentially with private ownership. Another races
a push against a pop using only the abstract rules for the two operations. -/
namespace Noel.HeapLang.Stack
open Jingle.BI Jingle.Std Carol
open scoped Carol.Local

variable [m : Model] [p : Program] (s : Stack p.code)
variable (a x : Val)

theorem roundtrip (xs : List Val) :
    closed (world p.code) => s.contents a xs ⊢
      WP (Expr.seq (s.push a x) fun _ => s.pop a)
        { r => ⌜r = .node [x]⌝ ∗ s.contents a xs } := by
  wp_closed
  have put : s.contents a xs ⊢ WP (s.push a x) { s.contents a (x :: xs) } :=
    Atomic.Triple.sequential (s.push_spec a x ∅) LawfulSet.empty_subset xs (fun _ => Complete.refl)
  iintro H
  wp_apply put using [H] as v H
  iapply (Atomic.Triple.sequential (s.pop_spec a ∅) LawfulSet.empty_subset (x :: xs))
  · intro _
    iintro H
    isimp only [List.tail_cons] at H
    iframe
    ipureintro
    rfl
  iexact H

def ns : Namespace := nroot.@(51 : Nat)

abbrev row : PropH :=
  Atomic.sharedState (s.contents a) (fun n => List.replicate n x) (fun _ => emp)

abbrev shared : PropH := inv ns (row s a x)

theorem make : a ↦ Val.node [] ⊢ |={⊤}=> shared s a x := by
  letI := s.store
  apply inv_alloc_from
  iintro H
  iexists 0
  isplitr []
  · isimp only [List.replicate_zero]
    iapply (s.init a)
    iexact H
  iempintro

theorem producer :
    closed (world p.code) => shared s a x ⊢ WP (s.push a x) { emp } := by
  wp_closed
  refine Complete.trans Noel.BI.sep_emp.mpr ?_
  apply Atomic.Triple.invariant (s.push_spec a x ∅) CoPset.subseteq_top LawfulSet.empty_subset
    (fun n => List.replicate n x) (fun _ => emp)
  intro n _
  iintro ⟨H,_,_⟩
  imodintro
  isplitr []
  · iexists (n+1)
    isimp only [List.replicate_succ]
    iframe
  iempintro

theorem consumer :
    closed (world p.code) => shared s a x ⊢ WP (s.pop a)
      { r => ⌜r = .unit ∨ r = .node [x]⌝ } := by
  wp_closed
  refine Complete.trans Noel.BI.sep_emp.mpr ?_
  apply Atomic.Triple.invariant (s.pop_spec a ∅) CoPset.subseteq_top LawfulSet.empty_subset
    (fun n => List.replicate n x) (fun _ => emp)
  intro n _
  iintro ⟨H,_,_⟩
  imodintro
  isplitr []
  · iexists (n-1)
    isimp only [List.tail_replicate] at H
    iframe
  ipureintro
  cases n with
  | zero => exact .inl rfl
  | succ n => rw [List.replicate_succ]; exact .inr rfl

def race (put : Val → Val → Expr) (take : Val → Expr) (v : Val) : Expr :=
  .seq (.alloc (.node [])) fun l =>
  .seq (.fork (put l v)) fun _ => take l

theorem run :
    closed (world p.code) => emp ⊢ WP (race s.push s.pop x)
      { r => ⌜r = .unit ∨ r = .node [x]⌝ } := by
  wp_closed
  unfold race
  iintro _
  wp_alloc l as Hl
  imod (make s l x) $$ Hl with #Hi
  ihave Hchild := producer s l x $$ [$Hi]
  wp_fork Hchild
  iapply (consumer s l x)
  iexact Hi

end Noel.HeapLang.Stack
