import Noel.HeapLang.Semantics
import Noel.Ghost.Heap
import Noel.Vault.Invariant
import Noel.Program.WP

/-! HeapLang fixes one physical heap role. Clients choose the remaining
banks independently, including any higher-order ghost resources. -/
namespace Noel.HeapLang
open Ghost
open scoped Noel.Logic

inductive HeapRole

class Model where
  layout : Signature
  [heap : InG layout HeapRole (Heap.Resource Nat Val)]

attribute [reducible] Model.layout
attribute [instance_reducible] Model.heap
attribute [scoped instance] Model.heap

abbrev singleHeap : Model := { layout := bank HeapRole (Heap.Resource Nat Val) }

class Program where
  code : Code

def heapName : Name HeapRole := ⟨0⟩

variable [m : Model]
abbrev resources := m.layout
abbrev PropH := iProp resources

def world (ρ : Code) : World (lang ρ) PropH where
  state h := Heap.interp heapName h
  forkPost _ := Connectives.emp

/-- Only addresses carry heap ownership. Clients can use the value
returned by allocation directly, without destructuring its tag. -/
noncomputable def pointsTo (a : Val) (q : Rat) (v : Val) : PropH :=
  match a with
  | .loc l => Heap.pointsTo heapName l q v
  | _ => Connectives.pure False

instance storePointsTo (a : Val) (q : Rat) (v : Val) : Storable (pointsTo a q v) := by
  cases a <;> unfold pointsTo <;> exact inferInstance

theorem pointsTo_location (a : Val) (q : Rat) (v : Val) :
    pointsTo a q v ⊢ₙ Connectives.pure (∃ l, a = .loc l) := by
  cases a
  case loc l => exact BI.pure_intro ⟨l,rfl⟩
  all_goals exact fun _ h => False.elim h

theorem pointsTo_split (a : Val) {p q : Rat} (hp : 0 < p) (hq : 0 < q) (v : Val) :
    pointsTo a (p + q) v = (pointsTo a p v ∗ₙ pointsTo a q v) := by
  cases a
  case loc l => exact Heap.split heapName l hp hq v
  all_goals
    apply Complete.antisymm
    · exact fun _ h => False.elim h
    · exact fun _ ⟨_, _, _, h, _⟩ => False.elim h

theorem pointsTo_halves (a v : Val) :
    pointsTo a 1 v = (pointsTo a (1/2) v ∗ₙ pointsTo a (1/2) v) := by
  have pos : (0 : Rat) < 1/2 := by grind
  simpa only [show (1/2 : Rat) + 1/2 = 1 by grind] using pointsTo_split a pos pos v

theorem pointsTo_agree (a : Val) (p q : Rat) (v u : Val) :
    pointsTo a p v ∗ₙ pointsTo a q u ⊢ₙ Connectives.pure (v = u ∧ p + q ≤ 1) := by
  cases a
  case loc l => exact Heap.agree heapName l p q v u
  all_goals exact fun _ ⟨_, _, _, h, _⟩ => False.elim h

theorem pointsTo_distinct (a b v u : Val) :
    pointsTo a 1 v ∗ₙ pointsTo b 1 u ⊢ₙ Connectives.pure (a ≠ b) := by
  by_cases e : a = b
  · subst b
    refine Complete.trans (pointsTo_agree a 1 1 v u) (BI.pure_spec.mpr fun h _ => ?_)
    exact False.elim ((show ¬ ((1 : Rat) + 1 ≤ 1) by grind) h.2)
  · exact BI.pure_intro e

end Noel.HeapLang
