import Examples.HeapLang.Linked

/-! These are linked clients of the same physical machine. The two shared
implementation-independent contracts are allowed to cross model boundaries. -/
open Lean in
run_cmd do
  for m in (← getEnv).header.moduleNames do
    for forbidden in #[`Examples.Cell, `Examples.Shared.Machine, `Examples.Closed,
        `Examples.Map.Interface, `Examples.Once.Slot, `Examples.Once.Store] do
      if forbidden.isPrefixOf m then throwError "HeapLang client imports a second machine from {m}"

namespace Noel.HeapLang.Tests
open Linked

example (h : State) (x : Val) :
    (lang (code id)).Safe (combined (.node [.nat 4, .node []]) 3 x) h
      (fun r => r = .unit ∨ r = .node [x]) :=
  combined_safe id h _ _ _

-- A positive input repeats. Only partial correctness is claimed.
example (h : State) : (lang (code Nat.succ)).Safe (Landin.knot 1 5) h (fun r => r = 0) :=
  knot_safe Nat.succ h 5

end Noel.HeapLang.Tests
