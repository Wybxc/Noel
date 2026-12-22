/-! A small-step language. Program parameters (including a code environment)
can occur in the definition of step. There is no logical lookup step. -/
namespace Noel

structure Language where
  Expr : Type
  Val : Type
  State : Type
  ofVal : Val → Expr
  toVal : Expr → Option Val
  step : Expr → State → Expr → State → List Expr → Prop
  to_of : ∀ v, toVal (ofVal v) = some v
  of_to : ∀ {e v}, toVal e = some v → ofVal v = e
  no_value_step : ∀ {e s e' s' fs}, step e s e' s' fs → toVal e = none

namespace Language
variable (L : Language)

def Reducible (e : L.Expr) (s : L.State) : Prop :=
  ∃ e' s' fs, L.step e s e' s' fs

structure PureStep (e e' : L.Expr) : Prop where
  nonvalue : L.toVal e = none
  progress : ∀ s, L.step e s e' s []
  unique : ∀ {s t s' fs}, L.step e s t s' fs → t = e' ∧ s' = s ∧ fs = []

/-- A physical spawn returns in the parent and appends exactly one child. -/
structure ForkStep (e child : L.Expr) (v : L.Val) : Prop where
  nonvalue : L.toVal e = none
  progress : ∀ s, L.step e s (L.ofVal v) s [child]
  unique : ∀ {s t s' fs}, L.step e s t s' fs → t = L.ofVal v ∧ s' = s ∧ fs = [child]

/-- A language can register the certificate once per atomic instruction. -/
class Atomic (e : L.Expr) : Prop where
  nonvalue : L.toVal e = none
  returns : ∀ {s t s' fs}, L.step e s t s' fs → ∃ v, L.toVal t = some v

/-- Both directions matter for demonic choice. -/
structure IsCtx (K : L.Expr → L.Expr) : Prop where
  nonvalue : ∀ {e}, L.toVal e = none → L.toVal (K e) = none
  lift : ∀ {e s e' s' fs}, L.step e s e' s' fs → L.step (K e) s (K e') s' fs
  reflect : ∀ {e s t s' fs}, L.toVal e = none → L.step (K e) s t s' fs →
    ∃ e', t = K e' ∧ L.step e s e' s' fs

/-- A language with sequential composition and a real step into its continuation. -/
class HasSeq where
  seq : L.Expr → (L.Val → L.Expr) → L.Expr
  ctx : ∀ k, L.IsCtx (fun e => seq e k)
  ret : ∀ v k, L.PureStep (seq (L.ofVal v) k) (k v)

end Language
end Noel
