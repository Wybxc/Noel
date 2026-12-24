import Examples.HeapLang.Atomic.Counter
import Examples.HeapLang.Atomic.Stack

/-! Both clients compile without the CAS implementation or its proof. -/
open Lean in
run_cmd do
  let imports := (← getEnv).header.moduleNames
  for m in #[`Noel.HeapLang.Modify, `Examples.HeapLang.Atomic.Provider] do
    if imports.contains m then throwError "Abstract client imports {m}"

namespace Noel.HeapLang.Tests
open Counter Ghost Jingle.BI Jingle.Std Carol
open scoped Carol.Local

variable [m : Model] [p : Program] (a : Val)

section
variable [InG resources Contribution (Heap.Resource Bool Nat)] (γ : Name Contribution)
variable (b : Counter p.code)

theorem separateTickets :
    closed (world p.code) => shared γ b a ∗ ticket γ true ∗ ticket γ false ⊢
      WP (race b.inc a) { r => ⌜result r⌝ } := by
  wp_closed
  unfold race
  iintro ⟨#Hi,Ht,Hf⟩
  fail_if_success ihave Hchild := child γ b a $$ [$Hi $Hf]
  ihave Hchild := child γ b a $$ [$Hi $Ht]
  wp_fork Hchild
  fail_if_success iclear Ht
  fail_if_success wp_apply (worker γ b a true) using [Hf] as v _
  wp_apply (worker γ b a false) using [Hf] as v ⟨%h,_⟩
  ipureintro
  exact h
end

variable (E F : CoPset) (Q : Val → PropH)

abbrev request : PropH :=
  Atomic.update E F (fun v => a ↦ v) (fun v (_ : Unit) => a ↦ v) (fun v _ => Q v)

section
variable (b : Counter p.code) (D : CoPset)
/--
info: b.increment a D : closed (world Program.code) =>
  ⊢ ATOMIC ⟨ n => b.value a n ⟩ (b.inc a) @ D ⟨ b.value a (n + 1) | Val.nat (n + 1) ⟩
-/
#guard_msgs (whitespace := lax) in
#check b.increment a D
variable [LogicFor (world p.code)]
/--
info: ATOMIC ⟨ n => b.value a n ⟩ (b.inc a) @ E, F
  ⟨ k => b.value a k | Val.nat (n + k) ⟩ : Local.Assertion
-/
#guard_msgs (whitespace := lax) in
#check ATOMIC ⟨ n => b.value a n ⟩ (b.inc a) @ E, F ⟨ k => b.value a k | .nat (n+k) ⟩

/-- The short mask reserves permissions and leaves execution at the full mask. -/
example :
   (ATOMIC ⟨ n => b.value a n ⟩ (b.inc a) @ D ⟨ b.value a (n+1) | .nat (n+1) ⟩) =
      Atomic.Triple (world p.code) (⊤ \ D) ∅ (b.inc a) (b.value a)
        (fun n (_ : Unit) => b.value a (n+1)) (fun n _ => .nat (n+1)) (run := ⊤) := rfl

/-- An explicit pair describes a different update protocol. -/
example :
   (ATOMIC ⟨ n => b.value a n ⟩ (b.inc a) @ E, F ⟨ k => b.value a k | .nat (n+k) ⟩) =
      Atomic.Triple (world p.code) E F (b.inc a) (b.value a)
        (fun _ k => b.value a k) (fun n k => .nat (n+k)) := rfl
end

open Lean Elab Tactic in
local elab "show_contract" : tactic => withMainContext do
  logInfo (← getMainTarget)

/--
info:
∗Hspec : ATOMIC ⟨ v => a ↦ v ⟩ e @ E, F ⟨ a ↦ v | v ⟩
∗Hu : request a E F Q
⊢ WP e @ E { v => Q v }
-/
#guard_msgs in
example (e : Expr) :
    closed (world p.code) =>
      (ATOMIC ⟨ v => a ↦ v ⟩ e @ E, F ⟨ a ↦ v | v ⟩) ∗ request a E F Q ⊢
        WP e @ E { v => Q v } := by
  wp_closed
  fail_if_success iintro ⟨#Hspec,Hu⟩
  iintro ⟨Hspec,Hu⟩
  show_contract
  iapply Hspec
  iexact Hu

example (e : Expr) (D : CoPset) :
    closed (world p.code) =>
      (ATOMIC ⟨ v => a ↦ v ⟩ e @ D ⟨ a ↦ v | v ⟩) ∗ request a (⊤ \ D) ∅ Q ⊢
        WP e { v => Q v } := by
  wp_closed
  iintro ⟨Hspec,Hu⟩
  iapply Hspec
  fail_if_success iclear Hspec
  iexact Hu

/-- A client hands out a choice, never two independent continuations. -/
theorem cancel :
    closed (world p.code) => request a E F Q ⊢
      WP (Expr.load a) @ E { request a E F Q } := by
  wp_closed
  iintro H
  imod H with ⟨%v,Ha,Hclose⟩
  fail_if_success icases Hclose with ⟨Habort,Hcommit⟩
  icases Hclose with ⟨Habort,-⟩
  wp_load Ha
  iapply Habort
  iexact Ha

example (e : Expr) :
    closed (world p.code) => request a E F Q ∗ WP e @ E { emp } ⊢ WP e @ E { emp } := by
  wp_closed
  iintro ⟨H,Hwp⟩
  fail_if_success imod H with ⟨%v,Ha,Hclose⟩
  iexact Hwp

example [LogicFor (world p.code)] :
    request a E F Q ∗ WP (Expr.load a) @ E { emp } ⊢ WP (Expr.load a) @ E { emp } := by
  iintro ⟨H,Hwp⟩
  fail_if_success imod H with ⟨%v,Ha,Hclose⟩
  iexact Hwp

end Noel.HeapLang.Tests
