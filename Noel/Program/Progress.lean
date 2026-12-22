import Noel.Program.Adequacy

/-! Schedule observations. The physical language is unchanged. A label is
the index of the selected thread, stable because forks append to the pool. -/
namespace Noel.Language
variable (L : Language)

inductive Scheduled : Nat → L.Config → L.Config → Prop
  | atThread {e s e' s' fs} (pre post : List L.Expr) (h : L.step e s e' s' fs) :
      Scheduled pre.length (pre ++ e :: post, s) ((pre ++ e' :: post) ++ fs, s')

theorem scheduled_iff (c d : L.Config) :
    (∃ i, L.Scheduled i c d) ↔ L.Descends d c := by
  rcases c with ⟨es,s⟩
  rcases d with ⟨ts,t⟩
  constructor
  · rintro ⟨i,h⟩
    cases h with
    | atThread pre post step => exact PoolStep.schedule pre post step
  · intro h
    change L.PoolStep es s ts t at h
    cases h with
    | schedule pre post step => exact ⟨_, Scheduled.atThread pre post step⟩

def Enabled (i : Nat) (c : L.Config) := ∃ d, L.Scheduled i c d

structure Run where
  state : Nat → L.Config
  actor : Nat → Nat
  step : ∀ n, L.Scheduled (actor n) (state n) (state (n+1))

namespace Run
variable {L : Language} (τ : L.Run)

def WeakFair : Prop :=
  ∀ i, (∃ n, ∀ m ≥ n, L.Enabled i (τ.state m)) → ∀ n, ∃ m ≥ n, τ.actor m = i

/-- A continuously enabled worker answers a pending request if no step
increases its rank and each of its own steps strictly decreases the rank.
This conditional lemma concerns one infinite run, with no memory fairness. -/
theorem response (fair : τ.WeakFair) (i n : Nat) (done : Nat → Prop) (rank : Nat → Nat)
    (ready : ∀ m ≥ n, ¬done m → L.Enabled i (τ.state m))
    (stay : ∀ m ≥ n, ¬done m → ¬done (m+1) → rank (m+1) ≤ rank m)
    (decrease : ∀ m ≥ n, ¬done m → ¬done (m+1) → τ.actor m = i → rank (m+1) < rank m) :
    ∃ m ≥ n, done m := by
  apply Classical.byContradiction
  intro bad
  have never : ∀ m ≥ n, ¬done m := fun m hm d => bad ⟨m,hm,d⟩
  have often := fair i ⟨n, fun m hm => ready m hm (never m hm)⟩
  have down (t : Nat) (ht : t ≥ n) : ∀ m ≥ t, rank m ≤ rank t := by
    intro m hm
    induction hm with
    | refl => exact Nat.le_refl _
    | @step k hk ih =>
      have h := Nat.le_trans ht hk
      exact Nat.le_trans (stay k h (never k h) (never _ (Nat.le_succ_of_le h))) ih
  have impossible (k : Nat) : ∀ t ≥ n, rank t = k → False := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro t ht rfl
      obtain ⟨m,hm,turn⟩ := often t
      have h := Nat.le_trans ht hm
      have next := Nat.le_succ_of_le h
      have less := decrease m h (never m h) (never _ next) turn
      exact ih _ (Nat.lt_of_lt_of_le less (down t ht m hm)) (m+1) next rfl
  exact impossible _ n (Nat.le_refl _) rfl

end Run
end Noel.Language
