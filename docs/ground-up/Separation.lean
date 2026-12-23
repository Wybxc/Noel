import Noel.Vault.Invariant

/- A separation between supported representation and exact denotation.
   The tests use only persistent handle fragments. The last theorem
   constructs the example by ordinary updates from an empty precondition. -/
namespace Noel.Paper.Representation
open Vault Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

variable {s : Ghost.Signature}

/-- Syntactically injective labels with a trivial installation cost. -/
def mark (c : Formula s) : Formula s := .disj (.pure True) c

def probe (c : Formula s) : Good (Res s.User (Formula s)) :=
  ⟨handleRes 1 (mark c), valid_handle_single _ _⟩

/-- A test of syntax at a fixed resource, independent of the ambient state.
    The ambient state supplies only evidence of the corresponding row. -/
def diagonal (s : Ghost.Signature) : iProp s where
  holds r := ∃ (c : Formula s) (i : Pos),
    ¬ (denote c).holds (probe c) ∧ r.val.handles i (mark c)
  grow := by
    rintro a b ⟨f,hf⟩ ⟨c,i,hc,hi⟩
    refine ⟨c,i,hc,?_⟩
    rw [← hf]
    exact Or.inl hi

def body (s : Ghost.Signature) : iProp s := box (diagonal s)

theorem test (c : Formula s) :
    (body s).holds (probe c) ↔ ¬ (denote c).holds (probe c) := by
  constructor
  · rintro ⟨_, d, i, hd, hi⟩
    have he : mark d = mark c := hi.2
    have : d = c := (Formula.disj.inj he).2
    subst d
    exact hd
  · intro hc
    exact ⟨trivial, c, 1, hc, rfl, rfl⟩

theorem noCode (s : Ghost.Signature) : ¬ ∃ c, denote c = body s := by
  rintro ⟨c,hc⟩
  have h := test c
  rw [hc] at h
  exact (fun hn => hn (h.mpr hn)) (fun hp => h.mp hp hp)

theorem supported (s : Ghost.Signature) : Storable (body s) (body s) :=
  fromBox _

/-- A claim about a row marked with false witnesses the existential. -/
theorem witness (s : Ghost.Signature) (N : Namespace) :
    (model s).token N (mark (.pure False)) ⊢ₙ diagonal s := by
  refine BI.exists_elim fun i => Complete.trans BI.sep_elim_right ?_
  intro r hr
  obtain ⟨f,hf⟩ := hr
  refine ⟨.pure False,i,fun h => h,?_⟩
  rw [← hf]
  exact Or.inl ⟨rfl,rfl⟩

theorem obtainBody (s : Ghost.Signature) (E : CoPset) (N : Namespace) :
    emp ⊢ₙ shift E E (body s) := by
  have init : emp ⊢ₙ denote (s := s) (mark (.pure False)) := by
    exact BI.or_intro_left_trans (BI.pure_intro trivial)
  refine Complete.trans init ?_
  refine Complete.trans ((model s).install (model_valid s) E N (mark (.pure False))) ?_
  exact MaskedUpdate.mono (BI.intuitionistically_mono (witness s N))

theorem install (s : Ghost.Signature) (E : CoPset) (N : Namespace) :
    emp ⊢ₙ shift E E (inv N (body s)) := by
  letI := supported s
  refine Complete.trans (obtainBody s E N) ?_
  exact Complete.trans (MaskedUpdate.mono (inv_alloc E N (body s))) MaskedUpdate.trans

#print axioms noCode
#print axioms supported
#print axioms install
end Noel.Paper.Representation
