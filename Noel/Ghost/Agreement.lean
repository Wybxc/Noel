import Noel.Ghost.Ownership

/-! A persistent agreement fragment. Allocation gives a fresh name and
agreement is about the value at that name, including function-valued data. -/
namespace Noel.Ghost
open RA Connectives
open scoped Noel.Logic

/-- A resource using its parameter in negative position. A fragment is
a graph. Validity requires that the graph have at most one member. -/
@[ext] structure Agreement (D : Type) where
  mem : D → Prop

namespace Agreement
variable {D : Type}

def single (d : D) : Agreement D := ⟨fun a => a = d⟩

instance : RA (Agreement D) where
  unit := ⟨fun _ => False⟩
  op x y := ⟨fun d => x.mem d ∨ y.mem d⟩
  valid x := ∀ a b, x.mem a → x.mem b → a = b
  core x := x
  assoc _ _ _ := Agreement.ext (funext fun _ => propext or_assoc)
  comm _ _ := Agreement.ext (funext fun _ => propext or_comm)
  unit_r _ := Agreement.ext (funext fun _ => or_false _)
  unit_ok := fun _ _ h => h.elim
  valid_left h := fun a b ha hb => h a b (.inl ha) (.inl hb)
  core_left _ := Agreement.ext (funext fun _ => or_self _)
  core_idem _ := rfl
  core_mono _ b := ⟨b,rfl⟩

theorem single_ok (a : D) : valid (single a) := fun _ _ h k => h.trans k.symm

theorem unique {a b : D} (v : valid (op (single a) (single b))) : a = b :=
  v a b (.inl rfl) (.inr rfl)

end Agreement

section Publisher
variable {U Role D : Type} [RA U] [InG U Role (Agreement D)]

abbrev announce (γ : Name Role) (d : D) : Assertion (Vault.Res U) :=
  own γ (Agreement.single d)

theorem unique (γ : Name Role) (x y : D) :
    announce (U := U) γ x ∗ₙ announce γ y ⊢ₙ Connectives.pure (x = y) := by
  unfold announce
  rw [own_op]
  exact Complete.trans (own_valid _ _)
    (BI.pure_spec.mpr fun h _ => BI.pure_intro (Agreement.unique h))

theorem reusable (γ : Name Role) (x : D) :
    announce (U := U) γ x ⊢ₙ box (announce γ x) :=
  own_persist γ _ rfl

theorem publish (U Role : Type) [RA U] [InG U Role (Agreement D)] (d : D) :
    (emp : Assertion (Vault.Res U)) ⊢ₙ BasicUpdate.upd (someOf fun γ : Name Role =>
      announce γ d) :=
  Complete.trans (own_alloc U Role _ (Agreement.single_ok d) 0)
    (BasicUpdate.mono (BI.some_elim fun i => Complete.trans BI.and_elim_r (BI.some_intro (F := fun γ : Name Role => announce (U := U) γ d) i)))
end Publisher

end Noel.Ghost
