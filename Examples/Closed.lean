import Examples.Cell
import Noel.Vault.Representation
import Noel.Program.Adequacy

/-! Check that all interfaces specialize to a single physical configuration.
Both proofs construct the initial resource and use physical adequacy. -/
namespace Noel.Cell
open Iris.BI Iris.Std Noel.Carol
open Noel.Vault
open scoped Noel.Carol.Local

/-- The sole cell has one state authority and one exclusive client view. -/
@[ext] structure Memory where
  auth : Exclusive Nat
  view : Exclusive Nat

def permits (a : Exclusive Nat) (n : Nat) : Prop := a = .unit ∨ a = .one n

private theorem project {a b : Exclusive Nat} {n : Nat}
    (h : permits (a.merge b) n) : permits a n := by
  cases a <;> cases b <;> simp_all [permits, Exclusive.merge]

instance memory : RA Memory where
  unit := ⟨.unit, .unit⟩
  op a b := ⟨a.auth.merge b.auth, a.view.merge b.view⟩
  valid r := ∃ n, permits r.auth n ∧ permits r.view n
  core _ := ⟨.unit, .unit⟩
  assoc := by
    intro a b c
    apply Memory.ext
    · cases a.auth <;> cases b.auth <;> cases c.auth <;> rfl
    · cases a.view <;> cases b.view <;> cases c.view <;> rfl
  comm := by
    intro a b
    apply Memory.ext
    · cases a.auth <;> cases b.auth <;> rfl
    · cases a.view <;> cases b.view <;> rfl
  unit_r := by
    intro a
    apply Memory.ext
    · cases a.auth <;> rfl
    · cases a.view <;> rfl
  unit_ok := ⟨0, Or.inl rfl, Or.inl rfl⟩
  valid_left := by
    rintro a b ⟨n, ha, hv⟩
    exact ⟨n, project ha, project hv⟩
  core_left := fun _ => rfl
  core_idem := fun _ => rfl
  core_mono := fun _ _ => ⟨⟨.unit, .unit⟩, rfl⟩

abbrev PropM := iProp Memory

def pointsTo (n : Nat) : PropM := userOwn (s := Memory) ⟨.unit, .one n⟩

def model (ρ : Code) : World (lang ρ) PropM where
  state n := userOwn (s := Memory) ⟨.one n, .unit⟩
  forkPost _ := BIBase.emp

/-- This example needs no heap read or write. It starts with state authority
alone and discharges the callback assumption with the identity implementation. -/
theorem safeCalls (ρ : Code) (f x s : Nat) (code : ∀ y, ρ f y = some (.ret y)) :
    (lang ρ).Safe (.seq (.call f x) (.call f)) s (fun y => y = x) := by
  apply adequacy (Vault.model Memory) (model ρ)
  letI := (Vault.model Memory).updates
  letI := Local.ofWorld (model ρ)
  let u : Memory := ⟨.one s, .unit⟩
  have hu : RA.valid u := ⟨s, Or.inr rfl, Or.inl rfl⟩
  let p : Nat → PropM := fun y => ⌜y = x⌝
  have startCall : emp ⊢ WP (f (f x)) { y => p y } :=
    BI.entails_trans (BI.pure_intro rfl) (linked (model ρ) f p x code)
  refine ⟨⟨start u, start_valid hu⟩, ?_⟩
  exact BI.sep_right (BI.entails_trans BI.sep_emp.mpr (BI.sep_right startCall))
    _ (start_pool (denote (s := Memory)) hu)

/-- Strong termination of one resolved call from an explicit initial split. -/
theorem totalIdentity (ρ : Code) (f x s : Nat) (code : ∀ y, ρ f y = some (.ret y)) :
    (lang ρ).Total (.call f x) s (fun y => y = x) := by
  apply total_adequacy (Vault.model Memory) (model ρ)
  letI := (Vault.model Memory).updates
  letI := Local.ofWorld (model ρ)
  let u : Memory := ⟨.one s, .unit⟩
  have hu : RA.valid u := ⟨s, Or.inr rfl, Or.inl rfl⟩
  let p : Nat → PropM := fun y => ⌜y = x⌝
  have startCall : emp ⊢ TWP (Expr.call f x) { y => p y } :=
    BI.entails_trans (BI.pure_intro rfl) (identityTotal (model ρ) f p code x)
  refine ⟨⟨start u, start_valid hu⟩, ?_⟩
  exact BI.sep_right (BI.entails_trans BI.sep_emp.mpr (BI.sep_right startCall))
    _ (start_pool (denote (s := Memory)) hu)

end Noel.Cell
