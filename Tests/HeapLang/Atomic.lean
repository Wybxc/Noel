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
