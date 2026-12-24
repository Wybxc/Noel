import Examples.HeapLang.Atomic.Interface
import Noel.HeapLang.Modify

/-! Three instances of the same verified CAS loop. The stack CAS compares
whole immutable lists by structural equality, including captured values. -/
namespace Noel.HeapLang.CAS

def bump : Val → Val × Val
  | .nat n => (.nat (n+1), .nat (n+1))
  | v => (v, v)

def put (v : Val) : Val → Val × Val
  | .node xs => (.node (v :: xs), .unit)
  | x => (x, .unit)

def take : Val → Val × Val
  | .node xs => (.node xs.tail, popped xs)
  | x => (x, .unit)

def code (rest : Code) : Code
  | 5, a, .unit => some (Modify.body 5 a a bump)
  | 6, .node [a,v], .unit => some (Modify.body 6 (.node [a,v]) a (put v))
  | 7, a, .unit => some (Modify.body 7 a a take)
  | tag, env, x => rest tag env x

variable [m : Model] (rest : Code)

abbrev counter : Counter (code rest) where
  inc := Modify.call 5
  value a n := a ↦ Val.nat n
  init _ := Complete.refl
  increment a D := by
    letI : Program := ⟨code rest⟩
    exact Modify.atomicSingle a D Val.nat Nat.succ (fun n => .nat (n+1)) bump (fun _ => rfl) rfl

abbrev stack : Stack (code rest) where
  push a v := Modify.call 6 (.node [a,v])
  pop := Modify.call 7
  contents a xs := a ↦ Val.node xs
  init _ := Complete.refl
  push_spec a v D := by
    letI : Program := ⟨code rest⟩
    exact Modify.atomicSingle a D Val.node (v :: ·) (fun _ => .unit) (put v) (fun _ => rfl) rfl
  pop_spec a D := by
    letI : Program := ⟨code rest⟩
    exact Modify.atomicSingle a D Val.node List.tail popped take (fun _ => rfl) rfl

end Noel.HeapLang.CAS
