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

/-- A linked client chooses the code table once for all closed contracts.
Primitive rules below still take a code table independently of Carol. -/
class Program where
  code : Code

abbrev machine [p : Program] : Carol.Local.Logic :=
  Carol.Local.ofWorld (world p.code)

attribute [scoped instance] machine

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

theorem upd_sep {P Q : PropS} :
    BasicUpdate.upd P ∗ₙ BasicUpdate.upd Q ⊢ₙ BasicUpdate.upd (P ∗ₙ Q) := by
  have h1 : BasicUpdate.upd P ∗ₙ BasicUpdate.upd Q ⊢ₙ
      BasicUpdate.upd (P ∗ₙ BasicUpdate.upd Q) :=
    BasicUpdate.frame_right (P := P) (R := BasicUpdate.upd Q)
  have h2 : P ∗ₙ BasicUpdate.upd Q ⊢ₙ BasicUpdate.upd (P ∗ₙ Q) := by
    have hstep : P ∗ₙ BasicUpdate.upd Q ⊢ₙ BasicUpdate.upd (Q ∗ₙ P) :=
      Complete.trans BI.sep_symm (BasicUpdate.frame_right (P := Q) (R := P))
    exact Complete.trans hstep
      (BasicUpdate.mono (BI.entails_of_eq (BI.comm (P := Q) (Q := P))))
  refine Complete.trans h1 ?_
  exact Complete.trans (BasicUpdate.mono h2) BasicUpdate.trans

theorem shift_basic {E F : CoPset} {P Q : PropS}
    (h : P ⊢ₙ BasicUpdate.upd Q) :
    S.shift E F emp ∗ₙ P ⊢ₙ S.shift E F Q := by
  rw [S.shift_eq (E := E) (F := F) (P := Q)]
  apply BI.wand_intro
  have hpool : S.shift E F emp ∗ₙ S.pool E ⊢ₙ BasicUpdate.upd (S.pool F) := by
    have hstep : S.shift E F emp ∗ₙ S.pool E ⊢ₙ
        BasicUpdate.upd (S.pool F ∗ₙ emp) := by
      change (S.pool E -∗ₙ BasicUpdate.upd (S.pool F ∗ₙ emp)) ∗ₙ S.pool E ⊢ₙ _
      exact BI.wand_elim Complete.refl
    have hs : S.pool F ∗ₙ emp ⊢ₙ S.pool F :=
      (BI.sep_emp (A := PropS) (P := S.pool F)).mp
    exact Complete.trans hstep (BasicUpdate.mono hs)
  have hComb : ((S.shift E F emp ∗ₙ P) ∗ₙ S.pool E) ⊢ₙ
      BasicUpdate.upd (S.pool F) ∗ₙ BasicUpdate.upd Q := by
    have heq : ((S.shift E F emp ∗ₙ P) ∗ₙ S.pool E) =
        ((S.shift E F emp ∗ₙ S.pool E) ∗ₙ P) := by ac_rfl
    rw [heq]
    exact BI.sep_mono hpool h
  exact Complete.trans hComb upd_sep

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
  let w : World (lang ρ) PropS := world ρ
  let X : Family (lang ρ) PropS := FP.least (stepWP w)
  let Q : Nat → PropS := fun r => Connectives.pure (r = v) ∗ₙ pt t
  change pt s ⊢ₙ twp w E e Q
  refine Complete.trans ?_ (twp_unfold w E e Q).mpr
  change pt s ⊢ₙ stepWP w (FP.least (stepWP w)) ⟨E, e, Q⟩
  rw [stepWP]
  have hn : (lang ρ).toVal e = none := (lang ρ).no_value_step step
  have hn' : asVal e = none := hn
  dsimp only
  rw [hn']
  apply BI.all_intro
  intro s0
  apply BI.wand_intro
  have heq : pt s ∗ₙ w.state s0 ⊢ₙ Connectives.pure (s0 = s) :=
    Complete.trans BI.sep_symm (Memory.agree wordName s0 s)
  refine pure_uses heq ?_
  intro hs0
  subst s0
  let A : PropS := shift ∅ E emp ∗ₙ (w.state s ∗ₙ pt s)
  have hGoal : w.state s ∗ₙ pt s ⊢ₙ
      shift E ∅ (Connectives.pure ((lang ρ).Reducible e s) ∧ₙ
        all fun e' => all fun s' => all fun fs =>
          Connectives.pure ((lang ρ).step e s e' s' fs) →ₙ
            shift ∅ E (w.state s' ∗ₙ X ⟨E, e', Q⟩ ∗ₙ children w X fs)) := by
    refine Complete.trans
      (MaskedUpdate.reserve (E := E) (F := ∅)
        (P := w.state s ∗ₙ pt s) (LawfulSet.empty_subset (s := E))) ?_
    refine MaskedUpdate.mono ?_
    change A ⊢ₙ _
    refine BI.and_intro (BI.pure_intro ⟨.ret v, t, [], step⟩) ?_
    refine BI.all_intro fun e' => BI.all_intro fun s' => BI.all_intro fun fs =>
      BI.pure_imp fun hist => ?_
    obtain ⟨he', hs', hfs⟩ := only e' s' fs hist
    subst e'
    subst s'
    subst fs
    have hPtX : pt t ⊢ₙ X ⟨E, .ret v, Q⟩ := by
      have hQv : pt t ⊢ₙ Q v := by
        change pt t ⊢ₙ Connectives.pure (v = v) ∗ₙ pt t
        rw [BI.pure_eq_emp rfl, BI.unit]
        exact Complete.refl
      exact Complete.trans hQv (twp_return w (E := E) (Q := Q) v)
    have hTarget : w.state t ∗ₙ pt t ⊢ₙ
        w.state t ∗ₙ X ⟨E, .ret v, Q⟩ ∗ₙ children w X [] := by
      have hChild : children w X [] = emp := rfl
      rw [hChild]
      refine BI.sep_right ?_
      exact Complete.trans hPtX BI.sep_emp.mpr
    have update : w.state s ∗ₙ pt s ⊢ₙ BasicUpdate.upd (w.state t ∗ₙ pt t) :=
      Memory.replace wordName s t
    exact shift_basic (Complete.trans update (BasicUpdate.mono hTarget))
  exact Complete.trans BI.sep_symm hGoal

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
