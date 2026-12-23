import Noel.Ghost.Heap
import Lean.Elab.Command

/-! Heap laws hold before a program or a language is supplied. -/
namespace Noel.Tests.Heap
open RA Ghost Ghost.Heap

open Lean in
run_cmd do
  for m in (← getEnv).header.moduleNames do
    for forbidden in #[`Noel.Program, `Noel.Canon, `Noel.Carol, `Noel.HeapLang, `Examples] do
      if forbidden.isPrefixOf m then throwError "Heap depends on {m}"

variable {L V : Type} (l : L) (v : V)

example : ¬ valid (fragment l 0 v) := fun ok => by
  have := (fragment_valid ok).1
  grind

example : ¬ valid (fragment l (-1) v) := fun ok => by
  have := (fragment_valid ok).1
  grind

example : ¬ valid (fragment l (3/2) v) := fun ok => by
  have := (fragment_valid ok).2
  grind

-- Values can include functions without an executable equality test.
example (s : Signature) (R : Type) [InG s R (Resource Bool (Nat → Nat))]
    (γ : Name R) (f : Nat → Nat) :
    Storable (pointsTo (s := s) γ true (1/2) f) := inferInstance

variable [DecidableEq L]

/-- A missing proof rule alone would not rule out a write. A second half
is an actual counterexample to the proposed frame-preserving change. -/
theorem noHalfWrite (h : Map L V) (present : h.lookup l = some v) (u : V) (ne : u ≠ v) :
    ¬ Changes (op (authority h) (fragment l (1/2) v))
      (op (authority (h.set l (some u))) (fragment l (1/2) u)) := by
  intro change
  have pos : (0 : Rat) < 1/2 := by grind
  have after := change (fragment l (1/2) v) (by
    rw [assoc, fragment_add l pos pos, show (1/2 : Rat) + 1/2 = 1 by grind]
    exact full_valid present)
  rw [assoc, comm] at after
  exact ne (fragment_agree (valid_left after)).1

/-- The same frame rules support freeing an address and allocating it again. -/
theorem reuse (h : Map L V) (present : h.lookup l = some v) (u : V)
    (frame : Resource L V) (ok : valid (op (op (authority h) (fragment l 1 v)) frame)) :
    valid (op (op (authority ((h.set l none).set l (some u))) (fragment l 1 u)) frame) :=
  alloc_change (h.lookup_set l none) u frame (free_change present frame ok)

end Noel.Tests.Heap
