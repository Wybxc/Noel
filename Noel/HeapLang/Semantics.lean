import Noel.Ghost.Heap.Map
import Noel.HeapLang.Syntax
import Noel.Program.Context

/-! Every fresh location is a possible allocation result. A freed address
can be reused. A dangling reference, a non-location operand, a non-closure
call or an unknown code label has no transition. -/
namespace Noel.HeapLang

abbrev State := Ghost.Heap.Map Nat Val

inductive Step (ρ : Code) : Expr → State → Expr → State → List Expr → Prop
  | enter {f c x b s} : ρ f c x = some b → Step ρ (.call (.closure f c) x) s b s []
  | alloc {s : State} {l v} : s.lookup l = none →
      Step ρ (.alloc v) s (.ret (.loc l)) (s.set l (some v)) []
  | load {s : State} {l v} : s.lookup l = some v →
      Step ρ (.load (.loc l)) s (.ret v) s []
  | store {s : State} {l v u} : s.lookup l = some v →
      Step ρ (.store (.loc l) u) s (.ret .unit) (s.set l (some u)) []
  | free {s : State} {l v} : s.lookup l = some v →
      Step ρ (.free (.loc l)) s (.ret .unit) (s.set l none) []
  /-- Return the observed value on both branches. Failure leaves the heap intact. -/
  | cas {s : State} {l v old new} : s.lookup l = some v →
      Step ρ (.cas (.loc l) old new) s (.ret v)
        (if v = old then s.set l (some new) else s) []
  | fork {e s} : Step ρ (.fork e) s (.ret .unit) s [e]
  | move {e s t s' fs k} : Step ρ e s t s' fs → Step ρ (.seq e k) s (.seq t k) s' fs
  | resume {v k s} : Step ρ (.seq (.ret v) k) s (k v) s []

abbrev lang (ρ : Code) : Language where
  Expr := Expr
  Val := Val
  State := State
  ofVal := .ret
  toVal := asVal
  step := Step ρ
  to_of := fun _ => rfl
  of_to := by
    intro e v h
    cases e <;> simp [asVal] at h
    rw [h]
  no_value_step := by intro _ _ _ _ _ h; cases h <;> rfl

instance sequencing (ρ : Code) : (lang ρ).HasSeq where
  seq := Expr.seq
  ctx k := {
    nonvalue := fun _ => rfl
    lift := fun h => Step.move h
    reflect := by
      intro e s t s' fs hn h
      cases h with
      | move h => exact ⟨_, rfl, h⟩
      | resume => contradiction
  }
  ret v k := {
    nonvalue := rfl
    progress := fun _ => Step.resume
    unique := by
      intro s t s' fs h
      cases h with
      | move h => cases h
      | resume => exact ⟨rfl, rfl, rfl⟩
  }

/-- Register the concrete constructor for Carol's evaluation search. -/
instance seqFrame {ρ : Code} {e : Expr} {k : Val → Expr} :
    Language.EvalFrame (lang ρ) (.seq e k) e (fun x => .seq x k) k :=
  Language.EvalFrame.seq (L := lang ρ)

variable {ρ : Code}

theorem entry {f : Nat} {c x : Val} {body : Expr} (h : ρ f c x = some body) :
    (lang ρ).PureStep (.call (.closure f c) x) body where
  nonvalue := rfl
  progress := fun _ => Step.enter h
  unique := by
    intro s t s' fs hs
    cases hs with
    | enter k => exact ⟨Option.some.inj (k.symm.trans h), rfl, rfl⟩

theorem forkStep (child : Expr) : (lang ρ).ForkStep (.fork child) child .unit where
  nonvalue := rfl
  progress := fun _ => .fork
  unique := by intro _ _ _ _ step; cases step; exact ⟨rfl,rfl,rfl⟩

scoped instance allocAtomic (v : Val) : (lang ρ).Atomic (.alloc v) where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_, rfl⟩

scoped instance loadAtomic (a : Val) : (lang ρ).Atomic (.load a) where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_, rfl⟩

scoped instance storeAtomic (a v : Val) : (lang ρ).Atomic (.store a v) where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_, rfl⟩

scoped instance freeAtomic (a : Val) : (lang ρ).Atomic (.free a) where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_, rfl⟩

scoped instance casAtomic (a old new : Val) : (lang ρ).Atomic (.cas a old new) where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_, rfl⟩

end Noel.HeapLang
