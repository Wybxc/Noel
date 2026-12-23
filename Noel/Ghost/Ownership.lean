import Noel.Ghost.Transport
import Noel.Vault.Storage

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

/-- Lift a local constructor, deriving the route from the same membership
proof that gives `own` its meaning. -/
def atomCode (γ : Name Role) (o : g.Op) (xs : g.Arg o → Formula s) : Formula s :=
  p.restrict Formula.atom (γ,o) xs

theorem denote_atom (γ : Name Role) (o : g.Op) (xs : g.Arg o → Formula s) :
    denote (atomCode γ o xs) = userOwn (component γ (g.emit o xs)) :=
  p.read Formula.atom denote userOwn (fun _ _ => rfl) (γ,o) xs

/-- A role selects an operation. First-order values take no assertion
arguments, so `own γ x` is the arity-zero case of `own γ o P`.
Unsupported arguments make the assertion false. -/
def own (γ : Name Role) (o : g.Op) (P : g.Arg o → iProp s := by exact Empty.elim) : iProp s where
  holds r := (∀ i, denote (codeOf (P i)) = P i) ∧
    (userOwn (component γ (g.emit o (fun i => codeOf (P i))))).holds r
  grow h a := ⟨a.1,(userOwn (component γ (g.emit o (fun i => codeOf (P i))))).grow h a.2⟩

instance storeOwn (γ : Name Role) (o : g.Op) (P : g.Arg o → iProp s) :
    Storable (own γ o P) :=
  .ofCode (.conj (.pure (∀ i, denote (codeOf (P i)) = P i))
    (atomCode γ o (fun i => codeOf (P i)))) (by
    unfold own
    rw [denote, denote, denote_atom]
    rfl)

/-- A receipt certifies the representability of each actual argument. -/
theorem own_storable (γ : Name Role) (o : g.Op) (P : g.Arg o → iProp s) (i : g.Arg o) :
    own γ o P ⊢ₙ Connectives.pure (Storable (P i)) :=
  fun _ h => Storable.ofCode _ (h.1 i)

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

private theorem valid_at (γ : Name Role) (x : g.Val (Formula s)) :
    userOwn (component (s := s) γ x) ⊢ₙ Connectives.pure (valid x) := by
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

private theorem fresh (s : Signature) (Role : Type) [InG s Role g] (x : g.Val (Formula s))
    (hx : valid x) (lower : Nat) :
    (emp : iProp s) ⊢ₙ upd (someOf fun γ : Name Role =>
      Connectives.pure (lower ≤ γ.index) ∧ₙ userOwn (component γ x)) := by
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

/-- Allocate an operation by proving its law for any interpretation of
the argument positions. The caller may request a lower bound on the name. -/
theorem own_alloc_with_from (s : Signature) (Role : Type) [InG s Role g]
    (o : g.Op) (P : g.Arg o → iProp s) [∀ i, Storable (P i)]
    (ok : ∀ {D : Type} (xs : g.Arg o → D), valid (g.emit o xs)) (lower : Nat) :
    (emp : iProp s) ⊢ₙ upd (someOf fun γ : Name Role =>
      Connectives.pure (lower ≤ γ.index) ∧ₙ own γ o P) := by
  refine Complete.trans (fresh s Role _ (ok (fun i => codeOf (P i))) lower)
    (BasicUpdate.mono (BI.exists_elim ?_))
  intro γ
  exact BI.exists_intro_trans γ (BI.and_mono_right (BI.and_intro
    (BI.pure_intro fun i => codeOf_spec (P i)) Complete.refl))

theorem own_alloc_with (s : Signature) (Role : Type) [InG s Role g]
    (o : g.Op) (P : g.Arg o → iProp s) [∀ i, Storable (P i)]
    (ok : ∀ {D : Type} (xs : g.Arg o → D), valid (g.emit o xs)) :
    (emp : iProp s) ⊢ₙ upd (someOf fun γ : Name Role => own γ o P) :=
  Complete.trans (own_alloc_with_from s Role o P ok 0)
    (BasicUpdate.mono (BI.exists_elim fun γ => BI.exists_intro_trans γ BI.and_elim_r))

/-- The same argument can occur in both operations. Quantifying over a
single encoding preserves that sharing in the update premise. -/
theorem own_update_with (γ : Name Role) {o o' : g.Op}
    {P : g.Arg o → iProp s} {Q : g.Arg o' → iProp s}
    (change : ∀ {D : Type} (encode : iProp s → D),
      Changes (g.emit o (encode ∘ P)) (g.emit o' (encode ∘ Q)))
    (inputs : (∀ i, Storable (P i)) → ∀ i, Storable (Q i) := by
      intro h
      first | exact h | infer_instance) :
    own γ o P ⊢ₙ upd (own γ o' Q) := by
  let b := port s Role g
  have h := Complete.trans (b.push_mono (Bank.single_change γ.index (change codeOf)).own)
    (b.push_update _)
  rw [b.push_own, b.push_own] at h
  intro r hr
  letI := inputs (fun i => own_storable γ o P i r hr)
  have into : userOwn (component (s := s) γ (g.emit o' (codeOf ∘ Q))) ⊢ₙ own γ o' Q :=
    BI.and_intro (BI.pure_intro fun i => codeOf_spec (Q i)) Complete.refl
  exact (BasicUpdate.mono into) r (h r hr.2)

theorem own_persist_with (γ : Name Role) (o : g.Op) (P : g.Arg o → iProp s)
    (copy : ∀ {D : Type} (xs : g.Arg o → D), core (g.emit o xs) = g.emit o xs) :
    own γ o P ⊢ₙ box (own γ o P) := by
  let b := port s Role g
  let x := g.emit o (fun i => codeOf (P i))
  have dup : userOwn (component (s := s) γ x) ⊢ₙ box (userOwn (component γ x)) := by
    apply Vault.own_box (a := b.put (Bank.single γ.index x))
    rw [← b.put_core, Bank.single_core, copy]
  rintro r ⟨h,ha⟩
  exact ⟨trivial,h,(dup r ha).2⟩

theorem own_agree (γ : Name Role) (o : g.Op) (P Q : g.Arg o → iProp s)
    (agree : ∀ {D : Type} (x y : g.Arg o → D), valid (op (g.emit o x) (g.emit o y)) → x = y) :
    own γ o P ∗ₙ own γ o Q ⊢ₙ Connectives.pure (P = Q) := by
  rintro r ⟨a,b,h,⟨hp,ha⟩,⟨hq,hb⟩⟩
  let x := fun i => codeOf (P i)
  let y := fun i => codeOf (Q i)
  have hv : valid (op (g.emit o x) (g.emit o y)) := by
    apply valid_at (s := s) γ _ r
    rw [← component_op, ← ownUser_op]
    exact ⟨a,b,h,ha,hb⟩
  have eq := agree x y hv
  exact funext fun i => (hp i).symm.trans ((congrArg denote (congrFun eq i)).trans (hq i))

section Plain
variable {M : Type} [RA M] [InG s Role M]

/-- At arity zero there is no representability condition. -/
theorem own_plain (γ : Name Role) (x : M) :
    own (s := s) γ x = userOwn (component γ x) :=
  Complete.antisymm (fun _ h => h.2) (fun _ h => ⟨(fun i => nomatch i),h⟩)

/-- Recognize a plain value even with a locally bound algebra. -/
instance storePlain (γ : Name Role) (x : M) : Storable (own (s := s) γ x) :=
  storeOwn (s := s) (g := M) γ x Empty.elim

theorem own_valid (γ : Name Role) (x : M) :
    own (s := s) γ x ⊢ₙ Connectives.pure (valid x) := by
  rw [own_plain]
  exact valid_at (s := s) (g := M) γ x

theorem own_op (γ : Name Role) (x y : M) :
    (own (s := s) γ x ∗ₙ own γ y) = own γ (op x y) := by
  rw [own_plain, own_plain, own_plain, ownUser_op, component_op]

theorem own_persist (γ : Name Role) (x : M) (h : core x = x) :
    own (s := s) γ x ⊢ₙ box (own γ x) :=
  own_persist_with (s := s) (g := M) γ x Empty.elim (fun _ => h)

theorem own_update (γ : Name Role) {x y : M} (change : Changes x y) :
    own (s := s) γ x ⊢ₙ upd (own γ y) := by
  exact own_update_with (s := s) (g := M) (o := x) (o' := y)
    (P := Empty.elim) (Q := Empty.elim) γ (fun _ => change)

theorem own_alloc_from (s : Signature) (Role : Type) [InG s Role M] (x : M)
    (hx : valid x) (lower : Nat) :
    (emp : iProp s) ⊢ₙ upd (someOf fun γ : Name Role =>
      Connectives.pure (lower ≤ γ.index) ∧ₙ own γ x) := by
  letI : ∀ i : Empty, Storable (s := s) (Empty.elim i) := fun i => nomatch i
  exact own_alloc_with_from s Role (g := M) x Empty.elim (fun _ => hx) lower

theorem own_alloc (s : Signature) (Role : Type) [InG s Role M] (x : M) (hx : valid x) :
    (emp : iProp s) ⊢ₙ upd (someOf fun γ : Name Role => own γ x) :=
  Complete.trans (own_alloc_from s Role x hx 0)
    (BasicUpdate.mono (BI.exists_elim fun γ => BI.exists_intro_trans γ BI.and_elim_r))

end Plain
end Noel.Ghost
