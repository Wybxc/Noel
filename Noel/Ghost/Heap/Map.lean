/-! Finite maps shared by physical semantics and logical ownership. -/
namespace Noel.Ghost.Heap

/-- Extensional maps. Finiteness ensures the existence of fresh addresses
when locations are natural numbers. -/
@[ext] structure Map (L V : Type) where
  lookup : L → Option V
  finite : ∃ keys : List L, ∀ l, lookup l ≠ none → l ∈ keys

namespace Map
variable {L V : Type}

def empty : Map L V := ⟨fun _ => none, [], fun _ h => False.elim (h rfl)⟩

@[simp] theorem lookup_empty (l : L) : (empty : Map L V).lookup l = none := rfl

theorem fresh (h : Map Nat V) : ∃ l, h.lookup l = none := by
  obtain ⟨ls, inside⟩ := h.finite
  have bound (xs : List Nat) : ∃ n, ∀ i ∈ xs, i < n := by
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons a xs ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨a + n + 1, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · have := hn i hi
        omega
  obtain ⟨l, hl⟩ := bound ls
  exact ⟨l, Classical.byContradiction fun ne => Nat.lt_irrefl l (hl l (inside l ne))⟩

variable [DecidableEq L] (h : Map L V) (l : L) (x : Option V)

def set : Map L V where
  lookup k := if k = l then x else h.lookup k
  finite := by
    obtain ⟨ls, inside⟩ := h.finite
    refine ⟨l :: ls, fun k hk => List.mem_cons.mpr ?_⟩
    by_cases e : k = l
    · exact .inl e
    · exact .inr (inside k (by simpa [e] using hk))

@[simp] theorem lookup_set : (h.set l x).lookup l = x := by simp [set]

@[simp] theorem lookup_set_ne {k : L} (ne : k ≠ l) :
    (h.set l x).lookup k = h.lookup k := by simp [set, ne]

@[simp] theorem set_set (y : Option V) : (h.set l x).set l y = h.set l y := by
  ext k
  by_cases eq : k = l <;> simp [eq]

theorem set_same (hx : h.lookup l = x) : h.set l x = h := by
  apply Map.ext
  funext k
  by_cases e : k = l
  · simp [e, hx]
  · exact lookup_set_ne h l x e
end Map

end Noel.Ghost.Heap
