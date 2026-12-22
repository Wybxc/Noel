import Examples.Closed
import Noel.Program.Invariant
import Noel.Vault.Storage
import Noel.Canon.Stage

/-! A one-word machine with compare-exchange. Separate ghost slots model
the physical word, a lock ticket, client data and two worker contributions. -/
namespace Noel.Shared
open Cell Iris.Std
open scoped Noel.Logic

inductive Slot where
  | word
  | ticket
  | payload
  | worker (i : Bool)
  deriving DecidableEq

abbrev User := Slot → Memory

instance userRA : RA User where
  unit _ := RA.unit
  op a b i := RA.op (a i) (b i)
  valid a := ∀ i, RA.valid (a i)
  core a i := RA.core (a i)
  assoc a b c := funext fun i => RA.assoc (a i) (b i) (c i)
  comm a b := funext fun i => RA.comm (a i) (b i)
  unit_r a := funext fun i => RA.unit_r (a i)
  unit_ok _ := RA.unit_ok
  valid_left := fun h i => RA.valid_left (h i)
  core_left a := funext fun i => RA.core_left (a i)
  core_idem a := funext fun i => RA.core_idem (a i)
  core_mono := by
    intro a b
    have h := fun i => RA.core_mono (a i) (b i)
    exact ⟨fun i => Classical.choose (h i), funext fun i => Classical.choose_spec (h i)⟩

abbrev PropS := Assertion (Vault.Res User)
abbrev S := Vault.store User
abbrev V := S.vault

scoped instance updates : MaskedUpdate PropS := S.updates

def single (i : Slot) (m : Memory) : User :=
  fun j => if j = i then m else RA.unit

def full (i : Slot) (n : Nat) := single i ⟨.one n,.one n⟩
def auth (i : Slot) (n : Nat) := single i ⟨.one n,.unit⟩
def frag (i : Slot) (n : Nat) := single i ⟨.unit,.one n⟩

abbrev pt (n : Nat) : PropS := V.own (frag .word n)
abbrev ptCode (n : Nat) : Vault.Formula User := .own (frag .word n)

def world (ρ : Code) : World (lang ρ) PropS where
  state n := V.own (auth .word n)
  forkPost _ := Connectives.emp

/-- A linked client chooses the code table once for all closed contracts.
Primitive rules below still take a code table independently of Carol. -/
class Program where
  code : Code

abbrev machine [p : Program] : Carol.Local.Logic :=
  Carol.Local.ofWorld (world p.code)

attribute [scoped instance] machine

variable {ρ : Code} {E : CoPset}

theorem loadAtomic : (lang ρ).Atomic .load where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_,rfl⟩

theorem storeAtomic (n : Nat) : (lang ρ).Atomic (.store n) where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_,rfl⟩

theorem casAtomic (old new : Nat) : (lang ρ).Atomic (.cas old new) where
  nonvalue := rfl
  returns := by intro _ _ _ _ h; cases h; exact ⟨_,rfl⟩

/-- Physical ownership for a deterministic, non-forking transition.
The state authority and the client view must be updated together. -/
theorem primitive {e : Expr} {s t v : Nat}
    (step : Step ρ e s (.ret v) t [])
    (only : ∀ e' t' fs, Step ρ e s e' t' fs → e' = .ret v ∧ t' = t ∧ fs = []) :
    pt s ⊢ₙ wp (world ρ) E e (fun r => Connectives.pure (r = v) ∗ₙ pt t) := by
  sorry -- GAP M1

theorem read (s : Nat) :
    pt s ⊢ₙ wp (world ρ) E .load (fun r => Connectives.pure (r = s) ∗ₙ pt s) :=
  primitive .load (by intro _ _ _ h; cases h; exact ⟨rfl,rfl,rfl⟩)

theorem write (s v : Nat) :
    pt s ⊢ₙ wp (world ρ) E (.store v) (fun r => Connectives.pure (r = 0) ∗ₙ pt v) :=
  primitive .store (by intro _ _ _ h; cases h; exact ⟨rfl,rfl,rfl⟩)

theorem cas (s old new : Nat) :
    pt s ⊢ₙ wp (world ρ) E (.cas old new)
      (fun r => Connectives.pure (r = s) ∗ₙ pt (if s = old then new else s)) :=
  primitive .cas (by intro _ _ _ h; cases h; exact ⟨rfl,rfl,rfl⟩)

/-- Open exactly one registered row for one atomic machine instruction. -/
theorem openAtomic (N : Namespace) (c : Vault.Formula User) {e : Expr}
    (a : (lang ρ).Atomic e) (R : PropS) (Q : Nat → PropS)
    (body : V.denote c ∗ₙ R ⊢ₙ wp (world ρ) (⊤ \ nclose N) e (fun v => V.denote c ∗ₙ Q v)) :
    V.token N c ∗ₙ R ⊢ₙ wp (world ρ) ⊤ e Q :=
  S.atomic (world ρ) (Vault.store_valid User) CoPset.subseteq_top c a R Q body

theorem spawn (child : Expr) :
    wp (world ρ) ⊤ child (fun _ => Connectives.emp) ⊢ₙ
      wp (world ρ) ⊤ (.fork child) (fun v => Connectives.pure (v = 0)) :=
  wp_fork (world ρ) (child := child)
    ⟨rfl,fun _ => Step.fork,by intro s t s' fs h; cases h; exact ⟨rfl,rfl,rfl⟩⟩

/-- A composed user resource can be split between the state and the caller. -/
theorem splitOwn (a b : User) :
    V.own (RA.op a b) ⊢ₙ V.own a ∗ₙ V.own b := by
  let ua : Vault.Res User := { Vault.empty with user := a }
  let ub : Vault.Res User := { Vault.empty with user := b }
  let uab : Vault.Res User := { Vault.empty with user := RA.op a b }
  have validUser : ∀ u : User, RA.valid u → Vault.Valid
      ({ Vault.empty with user := u } : Vault.Res User) := by
    intro u hu
    simp only [Vault.Valid, Vault.empty]
    refine ⟨hu, Vault.agrees_empty, Vault.agrees_empty, ?_, ?_, ?_, ?_⟩
    · intro i; simp
    · intro i; simp
    · refine ⟨[], ?_⟩
      intro i hi
      simp at hi
    · trivial
  intro r hr
  change Extends uab r.val at hr
  obtain ⟨f, hf⟩ := hr
  have huab : Vault.Valid uab := by
    have hv : RA.valid (RA.op uab f) := by
      rw [hf]
      exact r.property
    exact @RA.valid_left (Vault.Res User) _ _ f hv
  simp only [Vault.Valid, Vault.empty, uab] at huab
  have ha : RA.valid a := RA.valid_left huab.1
  have hb : RA.valid b := by
    apply RA.valid_left (b := a)
    rw [RA.comm]
    exact huab.1
  have hua : Vault.Valid ua := by
    dsimp only [ua]
    exact validUser a ha
  have hub : Vault.Valid ub := by
    dsimp only [ub]
    exact validUser b hb
  have hjoin : RA.op ua ub = uab := by
    change Vault.join ua ub = uab
    apply Vault.Res.ext <;>
      simp [ua, ub, uab, Vault.join, Vault.empty, Vault.Exclusive.merge]
  have hown : V.own (RA.op a b) = (V.own a ∗ₙ V.own b) := by
    change Assertion.own uab = (Assertion.own ua ∗ₙ Assertion.own ub)
    rw [← hjoin]
    exact (Vault.own_sep hua hub).symm
  rw [← hown]
  change Extends uab r.val
  exact ⟨f, hf⟩

/-- Close an execution with its actual starting cell and ghost resources. -/
theorem safe (u : User) {e : Expr} {s : Nat} {φ : Nat → Prop}
    (ok : RA.valid (RA.op (auth .word s) u))
    (spec : V.own u ⊢ₙ wp (world ρ) ⊤ e (fun v => Connectives.pure (φ v))) :
    (lang ρ).Safe e s φ := by
  apply adequacy S (world ρ)
  refine ⟨⟨_,Vault.start_valid ok⟩, ?_⟩
  exact BI.sep_right (Complete.trans (splitOwn (auth .word s) u) (BI.sep_right spec))
    _ (Vault.start_pool ok)

theorem initWord (s : Nat) : RA.valid (RA.op (auth .word s) (frag .word s)) := by
  intro i
  cases i
  · exact ⟨s,Or.inr rfl,Or.inr rfl⟩
  all_goals exact ⟨s,Or.inl rfl,Or.inl rfl⟩

end Noel.Shared
