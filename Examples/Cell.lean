import Examples.Twice

/-! A small front end for the same WP. A natural number can be either a
code address or ordinary data. The physical state is one such number. -/
namespace Noel.Cell
open Iris.BI Iris.Std Noel.Carol

inductive Expr where
  | ret (v : Nat)
  | call (address argument : Nat)
  | load
  | store (v : Nat)
  | cas (expected desired : Nat)
  | choose (left right : Expr)
  | fork (child : Expr)
  | seq (e : Expr) (k : Nat → Expr)

abbrev Code := Nat → Nat → Option Expr

def asVal : Expr → Option Nat
  | .ret v => some v
  | _ => none

inductive Step (ρ : Code) : Expr → Nat → Expr → Nat → List Expr → Prop
  | enter {f x b s} : ρ f x = some b → Step ρ (.call f x) s b s []
  | load {s} : Step ρ .load s (.ret s) s []
  | store {s v} : Step ρ (.store v) s (.ret 0) v []
  /-- Compare-exchange returns the observed value, including on failure. -/
  | cas {s old new} : Step ρ (.cas old new) s (.ret s) (if s = old then new else s) []
  | left {l r s} : Step ρ (.choose l r) s l s []
  | right {l r s} : Step ρ (.choose l r) s r s []
  | fork {e s} : Step ρ (.fork e) s (.ret 0) s [e]
  | move {e s t s' fs k} : Step ρ e s t s' fs → Step ρ (.seq e k) s (.seq t k) s' fs
  | resume {v k s} : Step ρ (.seq (.ret v) k) s (k v) s []

abbrev lang (ρ : Code) : Language where
  Expr := Expr
  Val := Nat
  State := Nat
  ofVal := .ret
  toVal := asVal
  step := Step ρ
  to_of := fun _ => rfl
  of_to := by
    intro e v h
    cases e <;> simp [asVal] at h
    rw [h]
  no_value_step := by intro _ _ _ _ _ h; cases h <;> rfl

instance calls (ρ : Code) : Local.Calls (lang ρ) := ⟨Expr.call⟩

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
instance seqFrame {ρ : Code} {e : Expr} {k : Nat → Expr} :
    Language.EvalFrame (lang ρ) (.seq e k) e (fun x => .seq x k) k :=
  Language.EvalFrame.seq (L := lang ρ)

theorem entry {ρ : Code} {f x : Nat} {b : Expr} (h : ρ f x = some b) :
    (lang ρ).PureStep (.call f x) b where
  nonvalue := rfl
  progress := fun _ => Step.enter h
  unique := by
    intro s t s' fs hs
    cases hs with
    | enter k => exact ⟨Option.some.inj (k.symm.trans h), rfl, rfl⟩

theorem unresolved {ρ : Code} {f x s : Nat} (h : ρ f x = none) :
    ¬ (lang ρ).Reducible (.call f x) s := by
  rintro ⟨_, _, _, step⟩
  cases step with
  | enter k => rw [h] at k; contradiction

variable {ρ : Code} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
variable (w : World (lang ρ) A) (f : Nat) (P : Nat → A)

open scoped Noel.Carol.Local

/-- The client uses just an assumption. It never unfolds the code environment. -/
theorem client (x : Nat) :
    letI := Local.ofWorld w
    Examples.Preserves (Expr.call f) P ∗ P x ⊢
      WP (f (f x)) { y => P y } := by
  letI := Local.ofWorld w
  iintro ⟨#Hf, Hx⟩
  wp_apply Hf using [Hx] as y Hy
  iapply Hf
  iexact Hy

/-- A provider can discharge the assumption by inspecting its entry steps. -/
theorem identity (code : ∀ x, ρ f x = some (.ret x)) :
    letI := Local.ofWorld w
    (⊢ Examples.Preserves (Expr.call f) P) := by
  letI := Local.ofWorld w
  istart
  imodintro
  iintro %x Hx
  iapply (wp_pure_step w (entry (code x)))
  wp_ret
  iexact Hx

/-- The same entry proof works under the least fixed point. -/
theorem identityTotal (code : ∀ x, ρ f x = some (.ret x)) (x : Nat) :
    letI := Local.ofWorld w
    P x ⊢ TWP (f x) { y => P y } := by
  letI := Local.ofWorld w
  iintro HP
  iapply (twp_pure_step w (entry (code x)))
  wp_ret
  iexact HP

/-- Composition eliminates the contract assumption at the same world. -/
theorem linked (x : Nat) (code : ∀ y, ρ f y = some (.ret y)) :
    letI := Local.ofWorld w
    P x ⊢ WP (f (f x)) { v => P v } :=
  BI.entails_trans BI.emp_sep.mpr
    (BI.entails_trans (BI.sep_mono (identity w f P code) BI.entails_refl)
      (client w f P x))

end Noel.Cell
