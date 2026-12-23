import Examples.HeapLang.Linked

/-! Check the shared code table on concrete inputs and arbitrary heaps. -/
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
