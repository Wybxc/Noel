import Noel.Ghost.Transport
import Noel.Vault.Representation

/-! Named ownership inside the concrete Vault. Generic libraries
can ask for a single InG. The selected route is fixed at assembly. -/
namespace Noel.Ghost
open RA Connectives BasicUpdate
open scoped Noel.Logic

open Vault

/-- Injection of user resources leaves every Vault component untouched. -/
def userPart (X C : Type) [RA X] : SubG X (Vault.Res X C) where
  put x := { (Vault.empty : Vault.Res X C) with user := x }
  get := Vault.Res.user
  get_put _ := rfl
  put_unit := rfl
  put_op x y := by
    change _ = Vault.join _ _
    apply Vault.Res.ext <;> simp [Vault.join,Vault.empty,Vault.Exclusive.merge]
  put_core _ := rfl
  get_valid _ h := h.1
  frame x f := by
    have eq : Vault.join { (Vault.empty : Vault.Res X C) with user := x } f = { f with user := op x f.user } := by
      apply Vault.Res.ext <;> simp [Vault.join,Vault.empty,Vault.Exclusive.merge]
    change Vault.Valid (Vault.join _ _) ↔ Vault.Valid f ∧ _
    rw [eq]
    exact ⟨fun h => ⟨⟨valid_left (by rw [comm]; exact h.1), h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩

variable {s g : Signature} {Role : Type} [p : InG s Role g]

abbrev port (s : Signature) (Role : Type) (g : Signature) [q : InG s Role g] :=
  (q.sub (Formula s)).thenInto (userPart s.User (Formula s))

/-- Initial resources and runtime ownership use the very same projection. -/
abbrev component (γ : Name Role) (a : g.Val (Formula s)) : s.User :=
  (p.sub (Formula s)).put (Bank.single γ.index a)

/-- The result type selects the environment. The name selects its algebra. -/
def own (γ : Name Role) (a : g.Val (Formula s)) : iProp s :=
  userOwn (component γ a)

/-- Lift a local constructor, deriving the route from the same membership
proof that gives `own` its meaning. -/
def atomCode (γ : Name Role) (o : g.Op) (xs : g.Arg o → Formula s) : Formula s :=
  p.restrict Formula.atom (γ,o) xs

theorem denote_atom (γ : Name Role) (o : g.Op) (xs : g.Arg o → Formula s) :
    denote (atomCode γ o xs) = own γ (g.emit o xs) :=
  p.read Formula.atom denote userOwn (fun _ _ => rfl) (γ,o) xs

instance storeOwn {M : Type} [RA M] [InG s Role M] (γ : Name Role) (x : M) :
    Storable (own (s := s) γ x) :=
  .ofCode (atomCode γ x Empty.elim) (denote_atom (s := s) (g := M) γ x Empty.elim)

theorem component_op (γ : Name Role) (x y : g.Val (Formula s)) :
    op (component (s := s) γ x) (component γ y) = component γ (op x y) := by
  unfold component
  rw [Bank.single_op, SubG.put_op]

theorem component_valid (γ : Name Role) (x : g.Val (Formula s)) :
    valid (component (s := s) γ x) ↔ valid x :=
  (SubG.valid_iff _ _).trans (Bank.single_valid γ.index x)

private theorem valid_fragment {R : Type} [RA R] {r : Good R} {x : R}
    (h : Extends x r.val) : valid x := by
  obtain ⟨f,hf⟩ := h
  exact valid_left (b := f) (hf.symm ▸ r.property : valid (op x f))

theorem own_valid (γ : Name Role) (x : g.Val (Formula s)) :
    own (s := s) γ x ⊢ₙ Connectives.pure (valid x) := by
  intro r hr
  exact (Bank.single_valid γ.index x).mp
    (((port s Role g).valid_iff _).mp (valid_fragment (r := r) hr))

/-- Split a linker-supplied resource independently of its product layout. -/
theorem ownUser_op (x y : s.User) :
    (userOwn x ∗ₙ userOwn y) = userOwn (op x y) := by
  let p := userPart s.User (Formula s)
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

theorem own_op (γ : Name Role) (x y : g.Val (Formula s)) :
    (own (s := s) γ x ∗ₙ own γ y) = own γ (op x y) := by
  change (userOwn (component γ x) ∗ₙ userOwn (component γ y)) = _
  rw [ownUser_op,component_op]
  rfl

theorem own_persist (γ : Name Role) (x : g.Val (Formula s)) (h : core x = x) :
    own (s := s) γ x ⊢ₙ box (own γ x) := by
  let p := port s Role g
  apply Vault.own_box (a := p.put (Bank.single γ.index x))
  rw [← p.put_core, Bank.single_core,h]

theorem own_update (γ : Name Role) {x y : g.Val (Formula s)} (change : Changes x y) :
    own (s := s) γ x ⊢ₙ upd (own γ y) := by
  let p := port s Role g
  have h := Complete.trans (p.push_mono (Bank.single_change γ.index change).own)
    (p.push_update _)
  rw [p.push_own, p.push_own] at h
  exact h

/-- Allocate beyond any requested lower bound, fresh against the unknown
frame. Only the chosen bank must be finite. -/
theorem own_alloc_from (s : Signature) (Role : Type) [InG s Role g] (x : g.Val (Formula s))
    (hx : valid x) (lower : Nat) :
    (emp : iProp s) ⊢ₙ upd (someOf fun γ : Name Role =>
      Connectives.pure (lower ≤ γ.index) ∧ₙ own γ x) := by
  let p := port s Role g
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

theorem own_alloc (s : Signature) (Role : Type) [InG s Role g]
    (x : g.Val (Formula s)) (hx : valid x) :
    (emp : iProp s) ⊢ₙ upd (someOf fun γ : Name Role => own γ x) :=
  Complete.trans (own_alloc_from s Role x hx 0) (BasicUpdate.mono
    (BI.some_elim fun γ => BI.witness γ BI.and_elim_r))

/-- Extend a library with an assertion-valued operation. The domain check
prevents any interpretation of fallback codes as the requested arguments.
Choice occurs only under the truth predicate, so client definitions
remain ordinary Lean definitions even when abstract in `P`. -/
def atom (γ : Name Role) (o : g.Op) (P : g.Arg o → iProp s) : iProp s where
  holds r := (∀ i, denote (codeOf (P i)) = P i) ∧
    (own γ (g.emit o (fun i => codeOf (P i)))).holds r
  grow h a := ⟨a.1,(own γ (g.emit o (fun i => codeOf (P i)))).grow h a.2⟩

instance storeAtom (γ : Name Role) (o : g.Op) (P : g.Arg o → iProp s) :
    Storable (atom γ o P) :=
  .ofCode (.conj (.pure (∀ i, denote (codeOf (P i)) = P i))
    (atomCode γ o (fun i => codeOf (P i)))) (by
    unfold atom
    rw [denote, denote, denote_atom]
    rfl)

theorem atom_alloc (s : Signature) (Role : Type) [InG s Role g]
    (o : g.Op) (P : g.Arg o → iProp s) [∀ i, Storable (P i)]
    (ok : ∀ args : g.Arg o → Formula s, valid (g.emit o args)) :
    (emp : iProp s) ⊢ₙ upd (someOf fun γ : Name Role => atom γ o P) := by
  refine Complete.trans (own_alloc s Role _ (ok (fun i => codeOf (P i))))
    (BasicUpdate.mono (BI.some_elim ?_))
  intro γ
  exact BI.witness γ (BI.and_intro (BI.pure_intro fun i => codeOf_spec (P i)) Complete.refl)

theorem atom_persist (γ : Name Role) (o : g.Op) (P : g.Arg o → iProp s)
    (copy : ∀ xs : g.Arg o → Formula s, core (g.emit o xs) = g.emit o xs) :
    atom γ o P ⊢ₙ box (atom γ o P) := by
  rintro r ⟨h,ha⟩
  exact ⟨trivial,h,(own_persist (s := s) γ _ (copy _) r ha).2⟩

theorem atom_agree (γ : Name Role) (o : g.Op) (P Q : g.Arg o → iProp s)
    (agree : ∀ x y : g.Arg o → Formula s, valid (op (g.emit o x) (g.emit o y)) → x = y) :
    atom γ o P ∗ₙ atom γ o Q ⊢ₙ Connectives.pure (P = Q) := by
  rintro r ⟨a,b,h,⟨hp,ha⟩,⟨hq,hb⟩⟩
  let x := fun i => codeOf (P i)
  let y := fun i => codeOf (Q i)
  have hv : valid (op (g.emit o x) (g.emit o y)) := by
    apply own_valid (s := s) γ _ r
    rw [← own_op]
    exact ⟨a,b,h,ha,hb⟩
  have eq := agree x y hv
  exact funext fun i => (hp i).symm.trans ((congrArg denote (congrFun eq i)).trans (hq i))

end Noel.Ghost
