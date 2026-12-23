import Noel.HeapLang.Semantics
import Lean.Elab.Command

/-! Physical tests without a word of program logic. -/
namespace Noel.HeapLang.Tests
open Lean in
run_cmd do
  for m in (← getEnv).header.moduleNames do
    for forbidden in #[`Noel.Ghost.Ownership, `Noel.Vault, `Noel.Program.WP,
        `Noel.Canon, `Noel.Carol, `Examples] do
      if forbidden.isPrefixOf m then throwError "HeapLang semantics depends on {m}"

variable {ρ : Code} (s : State) (l : Nat) (v : Val)

theorem unresolved (env : Val) (missing : ρ l env v = none) :
    ¬ (lang ρ).Reducible (.call (.closure l env) v) s := by
  rintro ⟨_, _, _, step⟩
  cases step with
  | enter code => rw [missing] at code; contradiction

theorem dangling : ¬ (lang ρ).Reducible (.load (.loc l)) (s.set l none) := by
  rintro ⟨_, _, _, step⟩
  cases step with
  | load present => simp at present

theorem doubleFree : ¬ (lang ρ).Reducible (.free (.loc l)) (s.set l none) := by
  rintro ⟨_, _, _, step⟩
  cases step with
  | free present => simp at present

example : ¬ (lang ρ).Reducible (.call (.nat l) v) s := by
  rintro ⟨_, _, _, step⟩
  cases step

example : ¬ (lang ρ).Reducible (.load (.nat l)) s := by
  rintro ⟨_, _, _, step⟩
  cases step

example : Step ρ (.alloc v) (s.set l none) (.ret (.loc l))
    ((s.set l none).set l (some v)) [] :=
  .alloc (s.lookup_set l none)

example (a b : Nat) :
    Step ρ (.alloc v) .empty (.ret (.loc a)) (Ghost.Heap.Map.empty.set a (some v)) [] ∧
    Step ρ (.alloc v) .empty (.ret (.loc b)) (Ghost.Heap.Map.empty.set b (some v)) [] :=
  ⟨.alloc rfl, .alloc rfl⟩

example : Val.closure 0 (.node [0, 1]) ≠ Val.closure 0 (.node [0, 2]) := by decide

end Noel.HeapLang.Tests
