import Noel.Ghost.Bank
import Noel.Vault.Storage

/-! Named ownership inside the concrete Vault. Generic libraries
can ask for a single InG. The selected route is fixed at assembly. -/
namespace Noel.Ghost
open RA Connectives BasicUpdate
open scoped Noel.Logic

variable {U Role M : Type} [RA U] [RA M] [InG U Role M]

abbrev port (U Role M : Type) [RA U] [RA M] [p : InG U Role M] :=
  p.route.thenInto (userPart U)

/-- The raw user component at one name. Used when assembling a world or a formula. -/
abbrev component (γ : Name Role) (a : M) : U :=
  InG.route (Role := Role) |>.put (Bank.single γ.index a)

/-- At a specification boundary, the result type selects U and the name selects the role. -/
abbrev own (γ : Name Role) (a : M) : Assertion (Vault.Res U) :=
  (Vault.vault U).own (component γ a)

theorem component_op (γ : Name Role) (x y : M) :
    op (component (U := U) γ x) (component γ y) = component γ (op x y) := by
  unfold component
  rw [Bank.single_op, SubG.put_op]

theorem component_valid (γ : Name Role) (x : M) :
    valid (component (U := U) γ x) ↔ valid x :=
  (SubG.valid_iff _ _).trans (Bank.single_valid γ.index x)

private theorem valid_fragment {R : Type} [RA R] {r : Good R} {x : R}
    (h : Extends x r.val) : valid x := by
  obtain ⟨f,hf⟩ := h
  exact valid_left (b := f) (hf.symm ▸ r.property : valid (op x f))

theorem own_valid (γ : Name Role) (x : M) :
    own (U := U) γ x ⊢ₙ Connectives.pure (valid x) := by
  intro r hr
  exact (Bank.single_valid γ.index x).mp
    (((port U Role M).valid_iff _).mp (valid_fragment (r := r) hr))

/-- Split a linker-supplied resource independently of its product layout. -/
theorem ownUser_op (x y : U) :
    ((Vault.vault U).own x ∗ₙ (Vault.vault U).own y) = (Vault.vault U).own (op x y) := by
  let p := userPart U
  let a := p.put x
  let b := p.put y
  change (Assertion.own a ∗ₙ Assertion.own b) = Assertion.own (p.put (op x y))
  rw [p.put_op]
  apply Complete.antisymm
  · rintro r ⟨s,t,⟨k,hk⟩,⟨f,hf⟩,⟨g,hg⟩⟩
    refine ⟨op (op f g) k,?_⟩
    rw [← assoc,Vault.op_perm4,hf,hg,hk]
  · intro r hr
    have hab : valid (op a b) := valid_fragment (r := r) hr
    exact ⟨⟨a,valid_left hab⟩,⟨b,valid_left (by rw [comm]; exact hab)⟩,hr,
      extends_refl _,extends_refl _⟩

theorem own_op (γ : Name Role) (x y : M) :
    (own (U := U) γ x ∗ₙ own γ y) = own γ (op x y) := by
  change ((Vault.vault U).own (component γ x) ∗ₙ (Vault.vault U).own (component γ y)) = _
  rw [ownUser_op,component_op]

theorem own_persist (γ : Name Role) (x : M) (h : core x = x) :
    own (U := U) γ x ⊢ₙ box (own γ x) := by
  let p := port U Role M
  apply Vault.own_box (a := p.put (Bank.single γ.index x))
  rw [← p.put_core, Bank.single_core,h]

theorem own_update (γ : Name Role) {x y : M} (change : Changes x y) :
    own (U := U) γ x ⊢ₙ upd (own γ y) := by
  let p := port U Role M
  let a := p.put (Bank.single γ.index x)
  let b := p.put (Bank.single γ.index y)
  intro r hr
  refine ⟨⟨a,valid_fragment (r := r) hr⟩,hr,?_⟩
  intro f hf
  obtain ⟨vf,hx⟩ := (p.frame _ f).mp (show valid (op a f) from hf)
  have h := p.get_valid f vf
  have vb : valid (op b f) := by
    refine (p.frame _ _).mpr ⟨vf,(Bank.join_at h).mpr ?_⟩
    have k := (Bank.join_at h).mp hx
    revert k
    cases (p.get f).lookup γ.index with
    | none =>
      change valid x → valid y
      simpa only [unit_r] using change unit
    | some z => exact change z
  exact ⟨⟨b,valid_left vb⟩,vb,extends_refl b⟩

/-- Allocate beyond any requested lower bound, fresh against the unknown
frame. Only the chosen bank must be finite. -/
theorem own_alloc (U Role : Type) [RA U] [InG U Role M] (x : M)
    (hx : valid x) (lower : Nat) :
    (emp : Assertion (Vault.Res U)) ⊢ₙ upd (someOf fun γ : Name Role =>
      Connectives.pure (lower ≤ γ.index) ∧ₙ own γ x) := by
  let p := port U Role M
  intro r _
  refine ⟨⟨unit,unit_ok⟩,⟨r.val,unit_left _⟩,?_⟩
  intro f hf
  have vf : valid f := by simpa only [unit_left] using (show valid (op unit f) from hf)
  have h := p.get_valid f vf
  obtain ⟨n,hn⟩ := h.1
  let i := max n lower
  let a := p.put (Bank.single i x)
  have v : valid (op a f) := by
    refine (p.frame _ _).mpr ⟨vf,(Bank.join_at h).mpr ?_⟩
    rw [hn i (Nat.le_max_left _ _)]
    exact hx
  let γ : Name Role := ⟨i⟩
  exact ⟨⟨a,valid_left v⟩,v,_,⟨γ,rfl⟩,Nat.le_max_right n lower,extends_refl a⟩

end Noel.Ghost
