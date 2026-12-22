import Noel.Vault.Resource

/-! A finite heterogeneous product of named resources. A bank records
presence independently of its payload, including the unit. -/
namespace Noel.Ghost
open RA

@[ext] structure Pair (X Y : Type) where
  left : X
  right : Y

scoped infixr:35 " ⊗ᵍ " => Pair

variable {X Y Z : Type} [RA X] [RA Y] [RA Z]

theorem unit_left (x : X) : op unit x = x := (comm _ _).trans (unit_r _)

theorem unit_core : core (unit : X) = unit :=
  (unit_r _).symm.trans (core_left _)

instance : RA (X ⊗ᵍ Y) where
  unit := ⟨unit,unit⟩
  op x y := ⟨op x.left y.left, op x.right y.right⟩
  valid x := valid x.left ∧ valid x.right
  core x := ⟨core x.left, core x.right⟩
  assoc := fun _ _ _ => Pair.ext (assoc _ _ _) (assoc _ _ _)
  comm := fun _ _ => Pair.ext (comm _ _) (comm _ _)
  unit_r := fun _ => Pair.ext (unit_r _) (unit_r _)
  unit_ok := ⟨unit_ok,unit_ok⟩
  valid_left h := ⟨valid_left h.1, valid_left h.2⟩
  core_left := fun _ => Pair.ext (core_left _) (core_left _)
  core_idem := fun _ => Pair.ext (core_idem _) (core_idem _)
  core_mono a b := by
    obtain ⟨x,hx⟩ := core_mono a.left b.left
    obtain ⟨y,hy⟩ := core_mono a.right b.right
    exact ⟨⟨x,y⟩,Pair.ext hx hy⟩

/-- Only the selected coordinate changes validity when a fragment is
added. This law quantifies over an arbitrary frame in the larger model. -/
structure SubG (X U : Type) [RA X] [RA U] where
  put : X → U
  get : U → X
  get_put : ∀ x, get (put x) = x
  put_unit : put unit = unit
  put_op : ∀ x y, put (op x y) = op (put x) (put y)
  put_core : ∀ x, put (core x) = core (put x)
  get_valid : ∀ f, valid f → valid (get f)
  frame : ∀ x f, valid (op (put x) f) ↔ valid f ∧ valid (op x (get f))

namespace SubG

theorem valid_iff (p : SubG X Y) (x : X) : valid (p.put x) ↔ valid x := by
  have u : p.get unit = unit := by rw [← p.put_unit, p.get_put]
  simpa only [u, unit_r, unit_ok, true_and] using p.frame x unit

def refl (X : Type) [RA X] : SubG X X where
  put := id
  get := id
  get_put _ := rfl
  put_unit := rfl
  put_op _ _ := rfl
  put_core _ := rfl
  get_valid _ h := h
  frame x f := ⟨fun h => ⟨valid_left (by rw [comm]; exact h),h⟩, And.right⟩

def left (X Y : Type) [RA X] [RA Y] : SubG X (X ⊗ᵍ Y) where
  put x := ⟨x,unit⟩
  get := Pair.left
  get_put _ := rfl
  put_unit := rfl
  put_op _ _ := Pair.ext rfl (unit_r _).symm
  put_core _ := Pair.ext rfl unit_core.symm
  get_valid _ h := h.1
  frame x f := by
    change valid (op x f.left) ∧ valid (op unit f.right) ↔
      (valid f.left ∧ valid f.right) ∧ valid (op x f.left)
    rw [unit_left]
    exact ⟨fun h => ⟨⟨valid_left (by rw [comm]; exact h.1),h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩

def right (X Y : Type) [RA X] [RA Y] : SubG Y (X ⊗ᵍ Y) where
  put y := ⟨unit,y⟩
  get := Pair.right
  get_put _ := rfl
  put_unit := rfl
  put_op _ _ := Pair.ext (unit_r _).symm rfl
  put_core _ := Pair.ext unit_core.symm rfl
  get_valid _ h := h.2
  frame y f := by
    change valid (op unit f.left) ∧ valid (op y f.right) ↔
      (valid f.left ∧ valid f.right) ∧ valid (op y f.right)
    rw [unit_left]
    exact ⟨fun h => ⟨⟨h.1,valid_left (by rw [comm]; exact h.2)⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩

def thenInto (p : SubG X Y) (q : SubG Y Z) : SubG X Z where
  put x := q.put (p.put x)
  get z := p.get (q.get z)
  get_put _ := by rw [q.get_put, p.get_put]
  put_unit := by rw [p.put_unit, q.put_unit]
  put_op _ _ := by rw [p.put_op, q.put_op]
  put_core _ := by rw [p.put_core, q.put_core]
  get_valid f h := p.get_valid _ (q.get_valid f h)
  frame x f := by
    rw [q.frame, p.frame]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,q.get_valid _ h.1,h.2⟩⟩
end SubG

/-- Validity bounds the support of each bank. Absent and present-with-unit
are different states, so composing two occupied cells cannot erase a key. -/
@[ext] structure Bank (M : Type) where
  lookup : Nat → Option M

namespace Bank
variable {M : Type} [RA M]

def merge : Option M → Option M → Option M
  | none, y => y
  | x, none => x
  | some x, some y => some (op x y)

def OK : Option M → Prop
  | none => True
  | some x => valid x

def Legal (x : Bank M) : Prop :=
  (∃ n, ∀ i, n ≤ i → x.lookup i = none) ∧ ∀ i, OK (x.lookup i)

def join (x y : Bank M) : Bank M := ⟨fun i => merge (x.lookup i) (y.lookup i)⟩

private theorem legalLeft {x y : Bank M} (h : Legal (join x y)) : Legal x := by
  obtain ⟨⟨n,hn⟩,hv⟩ := h
  constructor
  · refine ⟨n,fun i hi => ?_⟩
    have k : merge (x.lookup i) (y.lookup i) = none := hn i hi
    revert k
    cases x.lookup i <;> cases y.lookup i <;> simp [merge]
  · intro i
    have k : OK (merge (x.lookup i) (y.lookup i)) := hv i
    revert k
    cases x.lookup i <;> cases y.lookup i <;> simp [merge,OK]
    exact valid_left

private theorem extendCore (a b : Option M) :
    ∃ z, merge (a.map core) z = (merge a b).map core := by
  cases a with
  | none => exact ⟨b.map core,rfl⟩
  | some x =>
    cases b with
    | none => exact ⟨none,rfl⟩
    | some y =>
      obtain ⟨z,hz⟩ := core_mono x y
      exact ⟨some z,congrArg some hz⟩

instance : RA (Bank M) where
  unit := ⟨fun _ => none⟩
  op := join
  valid := Legal
  core x := ⟨fun i => (x.lookup i).map core⟩
  assoc x y z := by
    ext i
    cases hx : x.lookup i <;> cases hy : y.lookup i <;> cases hz : z.lookup i <;>
      simp [join,hx,hy,hz,merge,assoc]
  comm x y := by
    ext i
    cases hx : x.lookup i <;> cases hy : y.lookup i <;> simp [join,hx,hy,merge,comm]
  unit_r x := by ext i; cases hx : x.lookup i <;> simp [join,hx,merge]
  unit_ok := ⟨⟨0,fun _ _ => rfl⟩,fun _ => trivial⟩
  valid_left := legalLeft
  core_left x := by ext i; cases hx : x.lookup i <;> simp [join,hx,merge,core_left]
  core_idem x := by ext i; cases hx : x.lookup i <;> simp [hx,core_idem]
  core_mono x y := by
    let h := fun i => extendCore (x.lookup i) (y.lookup i)
    exact ⟨⟨fun i => Classical.choose (h i)⟩,
      Bank.ext (funext fun i => Classical.choose_spec (h i))⟩


def single (i : Nat) (a : M) : Bank M := ⟨fun k => if k = i then some a else none⟩

theorem single_op (i : Nat) (a b : M) :
    single i (op a b) = op (single i a) (single i b) := by
  change _ = join _ _
  ext k
  by_cases eq : k = i <;> simp [single,join,merge,eq]

theorem single_core (i : Nat) (x : M) :
    core (single i x) = single i (core x) := by
  apply Bank.ext
  funext k
  change ((single i x).lookup k).map core = _
  by_cases eq : k = i <;> simp [single,eq]

theorem single_valid (i : Nat) (x : M) : valid (single i x) ↔ valid x := by
  change Legal _ ↔ _
  constructor
  · intro h
    simpa [single,OK] using h.2 i
  · intro h
    refine ⟨⟨i+1,fun k hk => ?_⟩,fun k => ?_⟩
    · simp [single,show k ≠ i by omega]
    · by_cases eq : k = i <;> simp [single,eq,OK,h]

theorem join_at {i : Nat} {x : M} {f : Bank M} (hf : valid f) :
    valid (op (single i x) f) ↔ OK (merge (some x) (f.lookup i)) := by
  change Legal f at hf
  change Legal (join _ _) ↔ _
  constructor
  · intro h
    simpa [join,single] using h.2 i
  · intro h
    obtain ⟨⟨n,hn⟩,hv⟩ := hf
    refine ⟨⟨max (i+1) n,fun k hk => ?_⟩,fun k => ?_⟩
    · simp [join,single,show k ≠ i by omega,hn k (by omega),merge]
    · by_cases he : k = i
      · subst k; simpa [join,single] using h
      · simpa [join,single,he,merge] using hv k

end Bank

/-- Injection of user resources leaves every Vault component untouched. -/
def userPart (X : Type) [RA X] : SubG X (Vault.Res X) where
  put x := { Vault.empty with user := x }
  get := Vault.Res.user
  get_put _ := rfl
  put_unit := rfl
  put_op x y := by
    change _ = Vault.join _ _
    apply Vault.Res.ext <;> simp [Vault.join,Vault.empty,Vault.Exclusive.merge]
  put_core _ := rfl
  get_valid _ h := h.1
  frame x f := by
    have eq : Vault.join { Vault.empty with user := x } f = { f with user := op x f.user } := by
      apply Vault.Res.ext <;> simp [Vault.join,Vault.empty,Vault.Exclusive.merge]
    change Vault.Valid (Vault.join _ _) ↔ Vault.Valid f ∧ _
    rw [eq]
    exact ⟨fun h => ⟨⟨valid_left (by rw [comm]; exact h.1), h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩

/-- The role distinguishes independent uses of the same algebra.
Routes are supplied when linking. No left-biased membership search. -/
class InG (U Role M : Type) [RA U] [RA M] where
  route : SubG (Bank M) U

structure Name (Role : Type) where
  index : Nat

def Changes {M : Type} [RA M] (a b : M) : Prop :=
  ∀ f, valid (op a f) → valid (op b f)

end Noel.Ghost
