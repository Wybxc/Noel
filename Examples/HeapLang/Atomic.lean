import Examples.HeapLang.Atomic.Provider
import Examples.HeapLang.Atomic.Counter
import Examples.HeapLang.Atomic.Stack
import Noel.HeapLang.Adequacy

/-! Close both clients against the same table and arbitrary initial heap.
The stack needs only the physical heap. The counter client allocates an
independent ghost map with one key per worker. -/
namespace Noel.HeapLang.CAS
open Ghost

variable (rest : Code) (h : State)

theorem stack_safe (v : Val) :
    (lang (code rest)).Safe
      (Stack.race (fun a x => Modify.call 6 (.node [a,x])) (Modify.call 7) v) h
      (fun r => r = .unit ∨ r = .node [v]) :=
  letI : Model := singleHeap
  letI : Program := ⟨code rest⟩
  safe h (Stack.run (stack rest) v)

abbrev layout : Model where
  layout := bank HeapRole (Heap.Resource Nat Val) ⊕ᵍ
    bank Counter.Contribution (Heap.Resource Bool Nat)

theorem counter_safe :
    (lang (code rest)).Safe (Counter.program (Modify.call 5)) h Counter.result :=
  letI : Model := layout
  letI : Program := ⟨code rest⟩
  safe h (Counter.run (counter rest))

end Noel.HeapLang.CAS
