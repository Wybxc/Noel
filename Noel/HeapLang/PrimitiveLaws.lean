import Noel.HeapLang.Model
import Noel.Program.Rules

/-! Instructions terminate in one step. Carol can apply a total rule
directly to a partial goal, including under recursive hypotheses. -/
namespace Noel.HeapLang
open Ghost Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

variable [m : Model] {ρ : Code} {E : CoPset}

/-- The program may receive any fresh location. Each possible result
comes with full ownership of that binding. -/
theorem alloc (v : Val) :
    emp ⊢ₙ twp (world ρ) E (.alloc v) (fun a => pointsTo a 1 v) := by
  refine twp_primitive (world ρ) (fun _ => True) rfl (fun _ => BI.pure_intro trivial) ?_ ?_
  · intro s _
    obtain ⟨l, fresh⟩ := Heap.Map.fresh s
    exact ⟨_, _, _, Step.alloc fresh⟩
  · intro s _ t s' fs hs
    cases hs with
    | alloc fresh =>
      refine ⟨_, rfl, rfl, Complete.trans BI.sep_emp.mp ?_⟩
      exact Complete.trans (Heap.alloc heapName fresh v) basic_to_shift

private def Bound (a v : Val) (s : State) : Prop :=
  ∃ l, a = .loc l ∧ s.lookup l = some v

private theorem binding (a : Val) (q : Rat) (v : Val) (s : State) :
    (world ρ).state s ∗ₙ pointsTo a q v ⊢ₙ Connectives.pure (Bound a v s) := by
  cases a
  case loc l =>
    exact Complete.trans (Heap.lookup heapName s l q v) (BI.pure_mono fun h => ⟨l, rfl, h⟩)
  all_goals exact fun _ ⟨_, _, _, _, h⟩ => False.elim h

theorem load (a : Val) (q : Rat) (v : Val) :
    pointsTo a q v ⊢ₙ twp (world ρ) E (.load a)
      (fun r => Connectives.pure (r = v) ∗ₙ pointsTo a q v) := by
  refine twp_primitive (world ρ) (Bound a v) rfl (binding (ρ := ρ) a q v) ?_ ?_
  · rintro s ⟨l, rfl, present⟩
    exact ⟨_, _, _, Step.load present⟩
  · rintro s ⟨l, rfl, present⟩ t s' fs hs
    cases hs with
    | load observed =>
      obtain rfl := Option.some.inj (observed.symm.trans present)
      refine ⟨_, rfl, rfl, ?_⟩
      rw [(BI.pure_emp rfl).to_eq, BI.emp_sep.to_eq]
      exact BI.fupd_intro

theorem store (a v u : Val) :
    pointsTo a 1 v ⊢ₙ twp (world ρ) E (.store a u)
      (fun r => Connectives.pure (r = .unit) ∗ₙ pointsTo a 1 u) := by
  refine twp_primitive (world ρ) (Bound a v) rfl (binding (ρ := ρ) a 1 v) ?_ ?_
  · rintro s ⟨l, rfl, present⟩
    exact ⟨_, _, _, Step.store present⟩
  · rintro s ⟨l, rfl, present⟩ t s' fs hs
    cases hs with
    | store _ =>
      refine ⟨.unit, rfl, rfl, ?_⟩
      rw [(BI.pure_emp rfl).to_eq, BI.emp_sep.to_eq]
      exact Complete.trans (Heap.store heapName present u) basic_to_shift

theorem free (a v : Val) :
    pointsTo a 1 v ⊢ₙ twp (world ρ) E (.free a)
      (fun r => Connectives.pure (r = .unit)) := by
  refine twp_primitive (world ρ) (Bound a v) rfl (binding (ρ := ρ) a 1 v) ?_ ?_
  · rintro s ⟨l, rfl, present⟩
    exact ⟨_, _, _, Step.free present⟩
  · rintro s ⟨l, rfl, present⟩ t s' fs hs
    cases hs with
    | free _ =>
      refine ⟨.unit, rfl, rfl, ?_⟩
      rw [(BI.pure_emp rfl).to_eq]
      exact Complete.trans (Heap.free heapName present)
        (Complete.trans basic_to_shift (MaskedUpdate.mono BI.sep_emp.mpr))

theorem cas (a v old new : Val) :
    pointsTo a 1 v ⊢ₙ twp (world ρ) E (.cas a old new)
      (fun r => Connectives.pure (r = v) ∗ₙ pointsTo a 1 (if v = old then new else v)) := by
  refine twp_primitive (world ρ) (Bound a v) rfl (binding (ρ := ρ) a 1 v) ?_ ?_
  · rintro s ⟨l, rfl, present⟩
    exact ⟨_, _, _, Step.cas present⟩
  · rintro s ⟨l, rfl, present⟩ t s' fs hs
    cases hs with
    | cas observed =>
      obtain rfl := Option.some.inj (observed.symm.trans present)
      refine ⟨_, rfl, rfl, ?_⟩
      rw [(BI.pure_emp rfl).to_eq, BI.emp_sep.to_eq]
      split
      · exact Complete.trans (Heap.store heapName present new) basic_to_shift
      · exact BI.fupd_intro

/-- A known mismatch is read-only. -/
theorem cas_fail (a : Val) (q : Rat) (v old new : Val) (ne : v ≠ old) :
    pointsTo a q v ⊢ₙ twp (world ρ) E (.cas a old new)
      (fun r => Connectives.pure (r = v) ∗ₙ pointsTo a q v) := by
  refine twp_primitive (world ρ) (Bound a v) rfl (binding (ρ := ρ) a q v) ?_ ?_
  · rintro s ⟨l, rfl, present⟩
    exact ⟨_, _, _, Step.cas present⟩
  · rintro s ⟨l, rfl, present⟩ t s' fs hs
    cases hs with
    | cas observed =>
      have eq := Option.some.inj (observed.symm.trans present)
      refine ⟨_, rfl, rfl, ?_⟩
      rw [eq, ite_eq_right ne, (BI.pure_emp rfl).to_eq, BI.emp_sep.to_eq]
      exact BI.fupd_intro

theorem spawn (child : Expr) :
    wp (world ρ) ⊤ child (fun _ => emp) ⊢ₙ
      wp (world ρ) E (.fork child) (fun v => Connectives.pure (v = .unit)) :=
  wp_fork (world ρ) (forkStep child)

theorem spawn_total (child : Expr) :
    twp (world ρ) ⊤ child (fun _ => emp) ⊢ₙ
      twp (world ρ) E (.fork child) (fun v => Connectives.pure (v = .unit)) :=
  twp_fork (world ρ) (forkStep child)

end Noel.HeapLang
