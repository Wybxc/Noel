import Examples.Shared.Memory
import Noel.Program.Invariant
import Noel.Carol.Recursion
import Noel.Carol.Storage

/-! A machine requests one named physical word. The library using it
chooses all other components independently. -/
namespace Noel.Shared
open Cell Ghost Iris.Std
open Connectives MaskedUpdate
open scoped Noel.Logic

inductive Word

/-- The only resource requirement of the state interpretation. -/
class Model where
  layout : Signature
  [word : InG layout Word Memory]

attribute [reducible] Model.layout
attribute [instance_reducible] Model.word
attribute [scoped instance] Model.word

abbrev singleWord : Model := { layout := bank Word Memory }

variable [m : Model]
abbrev resources := m.layout
abbrev User := resources.User
abbrev PropS := iProp resources
abbrev S := Vault.model resources

def wordName : Name Word := ⟨0⟩
abbrev authority (n : Nat) : User := component wordName (Memory.owner n)
abbrev wordView (n : Nat) : User := component wordName (Memory.fragment n)
abbrev pt (n : Nat) : PropS := own wordName (Memory.fragment n)

def world (ρ : Code) : World (lang ρ) PropS where
  state n := own wordName (Memory.owner n)
  forkPost _ := Connectives.emp

/-- The code table selects a language. A library requests its program
environment separately, using LogicFor (world p.code). -/
class Program where
  code : Code

variable {ρ : Code} {E : CoPset}

omit m in
theorem loadAtomic : (lang ρ).Atomic .load where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_,rfl⟩

omit m in
theorem storeAtomic (n : Nat) : (lang ρ).Atomic (.store n) where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_,rfl⟩

omit m in
theorem casAtomic (old new : Nat) : (lang ρ).Atomic (.cas old new) where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_,rfl⟩

attribute [scoped instance] loadAtomic storeAtomic casAtomic

theorem pure_uses {p : Prop} {P Q : PropS}
    (hpq : P ⊢ₙ Connectives.pure p) (h : p → P ⊢ₙ Q) : P ⊢ₙ Q := by
  intro r hr
  exact (h (hpq r hr)) r hr

/-- Physical ownership for a deterministic, non-forking transition.
Prove termination once. A safety client can apply the resulting rule directly. -/
theorem primitive {e : Expr} {s t v : Nat}
    (step : Step ρ e s (.ret v) t [])
    (only : ∀ e' t' fs, Step ρ e s e' t' fs → e' = .ret v ∧ t' = t ∧ fs = []) :
    pt s ⊢ₙ twp (world ρ) E e (fun r => Connectives.pure (r = v) ∗ₙ pt t) := by
  refine twp_primitive (world ρ) (fun s₀ => s₀ = s) ((lang ρ).no_value_step step)
    (fun s₀ => Memory.agree wordName s₀ s) ?_ ?_
  · rintro _ rfl
    exact ⟨_, _, _, step⟩
  · rintro _ rfl e' t' fs hs
    obtain ⟨rfl, rfl, rfl⟩ := only e' t' fs hs
    refine ⟨v, rfl, rfl, ?_⟩
    rw [BI.pure_eq_emp (p := v = v) rfl, BI.unit]
    exact Complete.trans (Memory.replace wordName _ _) basic_to_shift

theorem read (s : Nat) :
    pt s ⊢ₙ twp (world ρ) E .load (fun r => Connectives.pure (r = s) ∗ₙ pt s) :=
  primitive .load (by intro _ _ _ h; cases h; exact ⟨rfl,rfl,rfl⟩)

theorem write (s v : Nat) :
    pt s ⊢ₙ twp (world ρ) E (.store v) (fun r => Connectives.pure (r = 0) ∗ₙ pt v) :=
  primitive .store (by intro _ _ _ h; cases h; exact ⟨rfl,rfl,rfl⟩)

theorem cas (s old new : Nat) :
    pt s ⊢ₙ twp (world ρ) E (.cas old new)
      (fun r => Connectives.pure (r = s) ∗ₙ pt (if s = old then new else s)) :=
  primitive .cas (by intro _ _ _ h; cases h; exact ⟨rfl,rfl,rfl⟩)

theorem spawn (child : Expr) :
    wp (world ρ) ⊤ child (fun _ => Connectives.emp) ⊢ₙ
      wp (world ρ) ⊤ (.fork child) (fun v => Connectives.pure (v = 0)) :=
  wp_fork (world ρ) (child := child)
    ⟨rfl,fun _ => Step.fork,by intro s t s' fs h; cases h; exact ⟨rfl,rfl,rfl⟩⟩

/-- A composed user resource can be split between the state and the caller. -/
theorem splitOwn (a b : User) :
    Vault.userOwn (s := resources) (RA.op a b) ⊢ₙ Vault.userOwn (s := resources) a ∗ₙ Vault.userOwn (s := resources) b :=
  BI.entails_of_eq (ownUser_op (s := resources) a b).symm

/-- Close an execution with its actual starting cell and ghost resources. -/
theorem safe (u : User) {e : Expr} {s : Nat} {φ : Nat → Prop}
    (ok : RA.valid (RA.op (authority s) u))
    (spec : Vault.userOwn (s := resources) u ⊢ₙ wp (world ρ) ⊤ e (fun v => Connectives.pure (φ v))) :
    (lang ρ).Safe e s φ := by
  apply adequacy S (world ρ)
  refine ⟨⟨_,Vault.start_valid ok⟩, ?_⟩
  have state : Vault.userOwn (s := resources) (authority s) ⊢ₙ (world ρ).state s :=
    BI.entails_of_eq (own_plain (s := resources) wordName (Memory.owner s)).symm
  exact BI.sep_right (Complete.trans (splitOwn (authority s) u) (BI.sep_mono state spec))
    _ (Vault.start_pool (Vault.denote (s := resources)) ok)

/-- Link a client that starts from the physical word alone. -/
theorem safeWord {e : Expr} {s : Nat} {φ : Nat → Prop}
    (spec : pt s ⊢ₙ wp (world ρ) ⊤ e (fun v => Connectives.pure (φ v))) :
    (lang ρ).Safe e s φ := by
  apply safe (wordView s)
  · unfold authority wordView
    rw [component_op, component_valid]
    exact Memory.full_valid s
  · exact Complete.trans (BI.entails_of_eq
      (own_plain (s := resources) wordName (Memory.fragment s)).symm) spec

end Noel.Shared
