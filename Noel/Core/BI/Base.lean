/-! A complete order for recursion, a closed monoidal structure for separation,
and independent capabilities for persistence, weakening and updates. -/
namespace Noel

class OrderOps (A : Type) where
  entails : A → A → Prop
  meet : (A → Prop) → A
  join : (A → Prop) → A

open OrderOps
namespace Logic
scoped infix:26 " ⊢ₙ " => OrderOps.entails
end Logic
open scoped Logic

structure Equivalent {A : Type} [OrderOps A] (P Q : A) : Prop where
  mp : P ⊢ₙ Q
  mpr : Q ⊢ₙ P

namespace Logic
scoped infix:26 " ⊣⊢ₙ " => Equivalent
end Logic

class Complete (A : Type) extends OrderOps A where
  refl {P : A} : P ⊢ₙ P
  trans {P Q T : A} : (P ⊢ₙ Q) → (Q ⊢ₙ T) → P ⊢ₙ T
  antisymm {P Q : A} : (P ⊢ₙ Q) → (Q ⊢ₙ P) → P = Q
  meet_spec {P : A} {S : A → Prop} : (P ⊢ₙ meet S) ↔ ∀ Q, S Q → P ⊢ₙ Q
  join_spec {S : A → Prop} {Q : A} : (join S ⊢ₙ Q) ↔ ∀ P, S P → P ⊢ₙ Q

class Connectives (A : Type) where
  emp : A
  pure : Prop → A
  and : A → A → A
  or : A → A → A
  imp : A → A → A
  sep : A → A → A
  wand : A → A → A

namespace Logic
scoped infixr:36 " ∗ₙ " => Connectives.sep
scoped infixr:33 " ∧ₙ " => Connectives.and
scoped infixr:31 " ∨ₙ " => Connectives.or
scoped infixr:28 " →ₙ " => Connectives.imp
scoped infixr:27 " -∗ₙ " => Connectives.wand
end Logic

open Connectives

/-- Complete BI. Both implications are residuals. There is no time parameter. -/
class BI (A : Type) extends Complete A, Connectives A where
  pure_spec {p : Prop} {Q : A} : (Connectives.pure p ⊢ₙ Q) ↔ (p → ∀ P : A, P ⊢ₙ Q)
  and_spec {P Q T : A} : (P ⊢ₙ Q ∧ₙ T) ↔ (P ⊢ₙ Q) ∧ (P ⊢ₙ T)
  or_spec {P Q T : A} : (P ∨ₙ Q ⊢ₙ T) ↔ (P ⊢ₙ T) ∧ (Q ⊢ₙ T)
  imp_adj {P Q T : A} : (P ∧ₙ Q ⊢ₙ T) ↔ (P ⊢ₙ Q →ₙ T)
  unit {P : A} : (emp ∗ₙ P) = P
  comm {P Q : A} : (P ∗ₙ Q) = (Q ∗ₙ P)
  assoc {P Q T : A} : ((P ∗ₙ Q) ∗ₙ T) = (P ∗ₙ (Q ∗ₙ T))
  wand_adj {P Q T : A} : (P ∗ₙ Q ⊢ₙ T) ↔ (P ⊢ₙ Q -∗ₙ T)

abbrev all {A : Type} [OrderOps A] {ι : Sort _} (P : ι → A) : A :=
  meet fun p => ∃ i, P i = p

abbrev someOf {A : Type} [OrderOps A] {ι : Sort _} (P : ι → A) : A :=
  join fun p => ∃ i, P i = p

namespace BI
section Order
variable {A : Type} [Complete A] {P Q T : A}
variable {ι : Sort _} {F G : ι → A}

theorem entails_refl : P ⊢ₙ P := Complete.refl
theorem entails_trans (h : P ⊢ₙ Q) (k : Q ⊢ₙ T) : P ⊢ₙ T := Complete.trans h k
theorem entails_of_eq {P Q : A} (h : P = Q) : P ⊢ₙ Q := by
  rw [h]
  exact Complete.refl
theorem equiv_iff : P = Q ↔ P ⊣⊢ₙ Q :=
  ⟨by rintro rfl; exact ⟨entails_refl, entails_refl⟩, fun h => Complete.antisymm h.mp h.mpr⟩

theorem sForall_intro {S : A → Prop} (h : ∀ a, S a → P ⊢ₙ a) : P ⊢ₙ meet S :=
  Complete.meet_spec.mpr h

theorem sForall_elim {S : A → Prop} (h : S P) : meet S ⊢ₙ P :=
  Complete.meet_spec.mp (entails_refl (P := meet S)) P h

theorem sExists_intro {S : A → Prop} (h : S P) : P ⊢ₙ join S :=
  Complete.join_spec.mp (entails_refl (P := join S)) P h

theorem sExists_elim {S : A → Prop} (h : ∀ a, S a → a ⊢ₙ P) : join S ⊢ₙ P :=
  Complete.join_spec.mpr h

theorem all_intro (h : ∀ i, P ⊢ₙ F i) : P ⊢ₙ all F := by
  apply sForall_intro
  rintro _ ⟨i, rfl⟩
  exact h i

theorem all_elim (i : ι) : all F ⊢ₙ F i := sForall_elim ⟨i, rfl⟩

theorem all_mono (h : ∀ i, F i ⊢ₙ G i) : all F ⊢ₙ all G :=
  all_intro fun i => entails_trans (all_elim i) (h i)

theorem some_intro (i : ι) : F i ⊢ₙ someOf F := sExists_intro ⟨i, rfl⟩

theorem some_elim (h : ∀ i, F i ⊢ₙ P) : someOf F ⊢ₙ P := by
  apply sExists_elim
  rintro _ ⟨i, rfl⟩
  exact h i
end Order

variable {A : Type} [BI A] {P Q T R : A} {p : Prop}

theorem pure_intro (hp : p) : P ⊢ₙ Connectives.pure p :=
  pure_spec.mp entails_refl hp P

theorem pure_elim' (h : p → Connectives.pure True ⊢ₙ P) : Connectives.pure p ⊢ₙ P :=
  pure_spec.mpr fun hp _ => entails_trans (pure_intro trivial) (h hp)

theorem and_intro (h : P ⊢ₙ Q) (k : P ⊢ₙ T) : P ⊢ₙ Q ∧ₙ T := and_spec.mpr ⟨h,k⟩
theorem and_elim_l : P ∧ₙ Q ⊢ₙ P := (and_spec.mp entails_refl).1
theorem and_elim_r : P ∧ₙ Q ⊢ₙ Q := (and_spec.mp entails_refl).2
theorem and_right (h : Q ⊢ₙ T) : P ∧ₙ Q ⊢ₙ P ∧ₙ T :=
  and_intro and_elim_l (entails_trans and_elim_r h)

theorem or_elim (h : P ⊢ₙ T) (k : Q ⊢ₙ T) : P ∨ₙ Q ⊢ₙ T := or_spec.mpr ⟨h,k⟩
theorem or_intro_l : P ⊢ₙ P ∨ₙ Q := (or_spec.mp entails_refl).1
theorem or_intro_r : Q ⊢ₙ P ∨ₙ Q := (or_spec.mp entails_refl).2
theorem or_left (h : P ⊢ₙ Q) : P ⊢ₙ Q ∨ₙ T := entails_trans h or_intro_l
theorem or_right (h : P ⊢ₙ T) : P ⊢ₙ Q ∨ₙ T := entails_trans h or_intro_r
theorem witness {ι : Sort _} {F : ι → A} (i : ι) (h : P ⊢ₙ F i) : P ⊢ₙ someOf F :=
  entails_trans h (some_intro i)
theorem imp_intro (h : P ∧ₙ Q ⊢ₙ T) : P ⊢ₙ Q →ₙ T := imp_adj.mp h
theorem imp_elim (h : P ⊢ₙ Q →ₙ T) : P ∧ₙ Q ⊢ₙ T := imp_adj.mpr h
theorem imp_right (h : Q ⊢ₙ T) : (P →ₙ Q) ⊢ₙ P →ₙ T :=
  imp_intro (entails_trans (imp_elim entails_refl) h)

theorem pure_imp (h : p → P ⊢ₙ Q) : P ⊢ₙ Connectives.pure p →ₙ Q :=
  imp_intro (entails_trans (and_intro and_elim_r and_elim_l)
    (imp_elim (pure_spec.mpr fun hp _ => imp_intro (entails_trans and_elim_r (h hp)))))

theorem emp_sep : emp ∗ₙ P ⊣⊢ₙ P := equiv_iff.mp unit
theorem sep_emp : P ∗ₙ emp ⊣⊢ₙ P := equiv_iff.mp (comm.trans unit)
theorem sep_symm : P ∗ₙ Q ⊢ₙ Q ∗ₙ P := (equiv_iff.mp comm).mp
theorem sep_assoc_l : (P ∗ₙ Q) ∗ₙ T ⊢ₙ P ∗ₙ Q ∗ₙ T := (equiv_iff.mp assoc).mp

theorem wand_intro (h : P ∗ₙ Q ⊢ₙ T) : P ⊢ₙ Q -∗ₙ T := wand_adj.mp h
theorem wand_elim (h : P ⊢ₙ Q -∗ₙ T) : P ∗ₙ Q ⊢ₙ T := wand_adj.mpr h
theorem sep_left (h : P ⊢ₙ Q) : P ∗ₙ R ⊢ₙ Q ∗ₙ R :=
  wand_elim (entails_trans h (wand_intro entails_refl))
theorem sep_right (h : P ⊢ₙ Q) : R ∗ₙ P ⊢ₙ R ∗ₙ Q :=
  entails_trans sep_symm (entails_trans (sep_left h) sep_symm)
theorem sep_mono (h : P ⊢ₙ Q) (k : T ⊢ₙ R) : P ∗ₙ T ⊢ₙ Q ∗ₙ R :=
  entails_trans (sep_left h) (sep_right k)
theorem wand_right (h : Q ⊢ₙ T) : (P -∗ₙ Q) ⊢ₙ P -∗ₙ T :=
  wand_intro (entails_trans (wand_elim entails_refl) h)

end BI

class Persistence (A : Type) [BI A] where
  keep : A → A
  mono {P Q : A} : (P ⊢ₙ Q) → keep P ⊢ₙ keep Q
  idem {P : A} : keep P ⊢ₙ keep (keep P)
  unit : emp ⊢ₙ keep emp
  conj {P Q : A} : keep P ∧ₙ keep Q ⊢ₙ keep (P ∧ₙ Q)
  absorb {P Q : A} : keep P ∗ₙ Q ⊢ₙ keep P
  split {P Q : A} : keep P ∧ₙ Q ⊢ₙ P ∗ₙ Q

abbrev box {A : Type} [BI A] [Persistence A] (P : A) : A := emp ∧ₙ Persistence.keep P

class Affine (A : Type) [BI A] : Prop where
  drop {P : A} : P ⊢ₙ emp

class BasicUpdate (A : Type) [BI A] where
  upd : A → A
  intro {P : A} : P ⊢ₙ upd P
  mono {P Q : A} : (P ⊢ₙ Q) → upd P ⊢ₙ upd Q
  trans {P : A} : upd (upd P) ⊢ₙ upd P
  frame_right {P R : A} : upd P ∗ₙ R ⊢ₙ upd (P ∗ₙ R)

instance sepAssociative (A : Type) [BI A] :
    Std.Associative (fun P Q : A => Connectives.sep P Q) where
  assoc := fun _ _ _ => BI.assoc

instance sepCommutative (A : Type) [BI A] :
    Std.Commutative (fun P Q : A => Connectives.sep P Q) where
  comm := fun _ _ => BI.comm

namespace BI
variable {A : Type} [BI A]

theorem sep_left_affine [Affine A] (P Q : A) : P ∗ₙ Q ⊢ₙ P :=
  entails_trans (sep_right (Affine.drop (P := Q))) sep_emp.mp

theorem sep_right_affine [Affine A] (P Q : A) : P ∗ₙ Q ⊢ₙ Q :=
  entails_trans (entails_trans sep_symm (sep_right (Affine.drop (P := P)))) sep_emp.mp

theorem sep_mid (R Q S : A) : (R ∗ₙ (Q ∗ₙ S)) = (Q ∗ₙ (R ∗ₙ S)) := by
  rw [← assoc, comm (P := R) (Q := Q), assoc]

theorem sep_perm4 {P Q R S : A} :
    (P ∗ₙ R) ∗ₙ (Q ∗ₙ S) ⊢ₙ (P ∗ₙ Q) ∗ₙ (R ∗ₙ S) := by
  have h : ((P ∗ₙ R) ∗ₙ (Q ∗ₙ S)) = ((P ∗ₙ Q) ∗ₙ (R ∗ₙ S)) := by
    rw [assoc, sep_mid R Q S, ← assoc]
  rw [h]
  exact entails_refl

theorem sep_rotate {P Q R : A} : ((P ∗ₙ Q) ∗ₙ R) = ((P ∗ₙ R) ∗ₙ Q) := by
  rw [assoc, comm (P := Q) (Q := R), ← assoc]

theorem keep_and_sep [Persistence A] (P Q : A) :
    Persistence.keep (P ∧ₙ Q) ⊢ₙ Persistence.keep (P ∗ₙ Q) := by
  have h1 : Persistence.keep (P ∧ₙ Q) ⊢ₙ
      Persistence.keep P ∧ₙ Persistence.keep Q :=
    and_intro (Persistence.mono and_elim_l) (Persistence.mono and_elim_r)
  have h2 : Persistence.keep P ∧ₙ Persistence.keep Q ⊢ₙ
      Persistence.keep (Persistence.keep P) ∧ₙ Persistence.keep Q :=
    and_intro (entails_trans and_elim_l Persistence.idem) and_elim_r
  have h3 : Persistence.keep (Persistence.keep P) ∧ₙ Persistence.keep Q ⊢ₙ
      Persistence.keep (Persistence.keep P ∧ₙ Q) :=
    Persistence.conj
  have h4 : Persistence.keep (Persistence.keep P ∧ₙ Q) ⊢ₙ
      Persistence.keep (P ∗ₙ Q) :=
    Persistence.mono (Persistence.split (P := P) (Q := Q))
  exact entails_trans h1 (entails_trans h2 (entails_trans h3 h4))

theorem keep_sep [Persistence A] (P Q : A) :
    Persistence.keep P ∗ₙ Persistence.keep Q ⊢ₙ Persistence.keep (P ∗ₙ Q) := by
  have hAnd : Persistence.keep P ∗ₙ Persistence.keep Q ⊢ₙ
      Persistence.keep P ∧ₙ Persistence.keep Q :=
    and_intro Persistence.absorb
      (entails_trans sep_symm Persistence.absorb)
  exact entails_trans hAnd (entails_trans Persistence.conj (keep_and_sep P Q))

theorem keep_dup [Persistence A] (P : A) :
    Persistence.keep P ⊢ₙ Persistence.keep P ∗ₙ Persistence.keep P :=
  entails_trans
    (and_intro Persistence.idem entails_refl)
    (Persistence.split (P := Persistence.keep P) (Q := Persistence.keep P))

theorem keep_elim [Persistence A] [Affine A] (P : A) :
    Persistence.keep P ⊢ₙ P :=
  entails_trans
    (entails_trans
      (and_intro entails_refl (Affine.drop (P := Persistence.keep P)))
      (Persistence.split (P := P) (Q := emp)))
    sep_emp.mp

theorem box_elim [Persistence A] [Affine A] (P : A) :
    box P ⊢ₙ P :=
  entails_trans and_elim_r (keep_elim P)

theorem box_dup [Persistence A] [Affine A] (P : A) :
    box P ⊢ₙ box P ∗ₙ box P := by
  have hBox : Persistence.keep P ⊢ₙ box P :=
    and_intro (Affine.drop (P := Persistence.keep P)) entails_refl
  exact entails_trans and_elim_r
    (entails_trans (keep_dup P) (sep_mono hBox hBox))

theorem pure_eq_emp [Affine A] {p : Prop} (h : p) :
    (Connectives.pure p : A) = emp :=
  Complete.antisymm (Affine.drop (P := Connectives.pure p)) (pure_intro h)

theorem pure_mono {p q : Prop} (h : p → q) :
    (Connectives.pure p : A) ⊢ₙ Connectives.pure q :=
  pure_elim' (fun hp => pure_intro (h hp))

theorem false_elim (P : A) : (Connectives.pure False : A) ⊢ₙ P :=
  pure_spec.mpr (fun h => False.elim h)

theorem sep_and_affine [Affine A] {P Q : A} : P ∗ₙ Q ⊢ₙ P ∧ₙ Q :=
  and_intro
    (entails_trans (sep_right (Affine.drop (P := Q))) sep_emp.mp)
    (entails_trans (entails_trans sep_symm (sep_right (Affine.drop (P := P)))) sep_emp.mp)

theorem sep_or_right {P Q R : A} :
    (P ∨ₙ Q) ∗ₙ R ⊢ₙ (P ∗ₙ R) ∨ₙ (Q ∗ₙ R) := by
  refine wand_elim ?_
  apply or_elim
  · apply wand_intro
    exact or_intro_l
  · apply wand_intro
    exact or_intro_r

theorem sep_or_left {P Q R : A} :
    R ∗ₙ (P ∨ₙ Q) ⊢ₙ (R ∗ₙ P) ∨ₙ (R ∗ₙ Q) := by
  refine entails_trans sep_symm ?_
  refine entails_trans sep_or_right ?_
  apply or_elim
  · exact entails_trans sep_symm (or_intro_l (P := R ∗ₙ P) (Q := R ∗ₙ Q))
  · exact entails_trans sep_symm (or_intro_r (P := R ∗ₙ P) (Q := R ∗ₙ Q))

theorem or_resolve_right {P Q C : A} (h : P ∗ₙ C ⊢ₙ Connectives.pure False) :
    (P ∨ₙ Q) ∗ₙ C ⊢ₙ Q ∗ₙ C :=
  entails_trans sep_or_right
    (or_elim (entails_trans h (false_elim (Q ∗ₙ C))) entails_refl)

theorem or_resolve_left {P Q C : A} (h : Q ∗ₙ C ⊢ₙ Connectives.pure False) :
    (P ∨ₙ Q) ∗ₙ C ⊢ₙ P ∗ₙ C :=
  entails_trans sep_or_right
    (or_elim entails_refl (entails_trans h (false_elim (P ∗ₙ C))))

theorem sep_some_left {ι : Type} (P : A) (F : ι → A) :
    P ∗ₙ someOf F ⊢ₙ someOf fun i => P ∗ₙ F i := by
  have h : someOf F ⊢ₙ P -∗ₙ someOf (fun i => P ∗ₙ F i) := by
    apply some_elim
    intro i
    refine entails_trans (wand_intro (P := F i) (Q := P)
      (T := P ∗ₙ F i) sep_symm) ?_
    exact wand_right (some_intro (F := fun j => P ∗ₙ F j) i)
  exact entails_trans sep_symm (wand_elim h)

theorem some_sep {ι κ : Type} (F : ι → A) (G : κ → A) :
    someOf F ∗ₙ someOf G ⊢ₙ someOf fun p : ι × κ => F p.1 ∗ₙ G p.2 := by
  refine entails_trans (sep_some_left (someOf F) G) ?_
  apply some_elim
  intro c2
  refine entails_trans sep_symm ?_
  refine entails_trans (sep_some_left (G c2) F) ?_
  apply some_elim
  intro c1
  exact entails_trans sep_symm
    (some_intro (F := fun p : ι × κ => F p.1 ∗ₙ G p.2) (c1, c2))

theorem some_left_elim {ι : Type} {F : ι → A} {P T : A}
    (h : ∀ i, F i ∗ₙ P ⊢ₙ T) : someOf F ∗ₙ P ⊢ₙ T := by
  have h1 : someOf F ∗ₙ P ⊢ₙ someOf (fun i => F i ∗ₙ P) := by
    refine entails_trans sep_symm ?_
    refine entails_trans (sep_some_left P F) ?_
    apply some_elim
    intro i
    exact entails_trans sep_symm (some_intro (F := fun j => F j ∗ₙ P) i)
  exact entails_trans h1 (some_elim h)

theorem some_elim_mid {ι : Type} {F : ι → A} {P Q T : A}
    (h : ∀ i, P ∗ₙ (F i ∗ₙ Q) ⊢ₙ T) : P ∗ₙ (someOf F ∗ₙ Q) ⊢ₙ T := by
  have hrw : (P ∗ₙ (someOf F ∗ₙ Q)) = (someOf F ∗ₙ (P ∗ₙ Q)) :=
    sep_mid P (someOf F) Q
  rw [hrw]
  apply some_left_elim
  intro i
  rw [sep_mid (F i) P Q]
  exact h i

end BI

end Noel
