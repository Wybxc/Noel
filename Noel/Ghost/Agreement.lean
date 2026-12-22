import Noel.Ghost.Ownership
import Noel.Ghost.Naming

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

/-- One saved predicate is agreement on a family of codes. A single
saved assertion is the same construction at the singleton index. -/
abbrev Saved (I : Type) : Signature where
  Op := Unit
  Arg _ := I
  Val D := Agreement (I → D)
  alg _ := inferInstance
  emit _ xs := Agreement.single xs

variable {s : Signature} {Role I : Type}

abbrev savedPred [InG s Role (Saved I)] (γ : Name Role) (P : I → iProp s) : iProp s :=
  own γ () P

abbrev saved [InG s Role (Saved Unit)] (γ : Name Role) (P : iProp s) : iProp s :=
  savedPred γ (fun _ : Unit => P)

/-- These two heads let Lean synthesize storage under a dependent binder. -/
instance storeSavedPred [InG s Role (Saved I)] (γ : Name Role) (P : I → iProp s) :
    Storable (savedPred γ P) :=
  storeOwn (s := s) (g := Saved I) γ () P

instance storeSaved [InG s Role (Saved Unit)] (γ : Name Role) (P : iProp s) :
    Storable (saved γ P) :=
  storeSavedPred γ (fun _ : Unit => P)

theorem savedPred_alloc (Role : Type) [InG s Role (Saved I)]
    (P : I → iProp s) [∀ i, Storable (P i)] :
    (emp : iProp s) ⊢ₙ BasicUpdate.upd (someOf fun γ : Name Role => savedPred γ P) :=
  own_alloc_with s Role () P (fun _ => Agreement.single_ok _)

theorem savedPred_agree [InG s Role (Saved I)] (γ : Name Role) (P Q : I → iProp s) :
    savedPred γ P ∗ₙ savedPred γ Q ⊢ₙ Connectives.pure (P = Q) :=
  own_agree (s := s) (g := Saved I) γ () P Q fun _ _ => Agreement.unique

theorem savedPred_persist [InG s Role (Saved I)] (γ : Name Role) (P : I → iProp s) :
    savedPred γ P ⊢ₙ box (savedPred γ P) :=
  own_persist_with (s := s) (g := Saved I) γ () P fun _ => rfl

variable [InG s Role (Saved Unit)]

theorem saved_alloc (Role : Type) [InG s Role (Saved Unit)]
    (P : iProp s) [Storable P] :
    (emp : iProp s) ⊢ₙ BasicUpdate.upd (someOf fun γ : Name Role => saved γ P) :=
  savedPred_alloc Role (fun _ : Unit => P)

theorem saved_agree (γ : Name Role) (P Q : iProp s) :
    saved γ P ∗ₙ saved γ Q ⊢ₙ Connectives.pure (P = Q) :=
  Complete.trans (savedPred_agree γ (fun _ : Unit => P) (fun _ => Q))
    (BI.pure_spec.mpr fun h _ => BI.pure_intro (congrFun h ()))

/-- A receipt certifies that the argument has an exact representation.
This supplies the evidence needed to install a received payload. -/
theorem saved_storable (γ : Name Role) (P : iProp s) :
    saved γ P ⊢ₙ Connectives.pure (Storable P) := by
  exact own_storable (s := s) (g := Saved Unit) γ () (fun _ => P) ()

theorem saved_persist (γ : Name Role) (P : iProp s) :
    saved γ P ⊢ₙ box (saved γ P) :=
  savedPred_persist γ (fun _ : Unit => P)

/-- Forget the assembly and publication capabilities when exporting a client API. -/
abbrev naming (s : Signature) (Role : Type) [InG s Role (Saved Unit)] : Naming (iProp s) :=
  ⟨Name Role, saved, saved_agree⟩

end Noel.Ghost
