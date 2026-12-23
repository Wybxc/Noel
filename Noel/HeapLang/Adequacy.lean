import Noel.HeapLang.Model
import Noel.Program.Adequacy

/-! Initialize a concrete pool from any finite starting heap. A client
can also supply compatible fragments and independently linked ghost state. -/
namespace Noel.HeapLang
open Ghost Jingle.Std Connectives
open scoped Noel.Logic

variable [m : Model] {ρ : Code} {e : Expr} {φ : Val → Prop}

abbrev authority (h : State) : resources.User := component heapName (Heap.authority h)

private theorem initial (ρ : Code) (h : State) (u : resources.User)
    (ok : RA.valid (RA.op (authority h) u)) {P : PropH}
    (proof : Vault.userOwn (s := resources) u ⊢ₙ P) :
    ∃ r, ((Vault.model resources).pool ⊤ ∗ₙ (world ρ).state h ∗ₙ P).holds r := by
  refine ⟨⟨_, Vault.start_valid ok⟩, ?_⟩
  have state : Vault.userOwn (s := resources) (authority h) ⊢ₙ (world ρ).state h :=
    BI.entails_of_eq (own_plain (s := resources) heapName (Heap.authority h)).symm
  have parts := BI.entails_of_eq (ownUser_op (s := resources) (authority h) u).symm
  exact BI.sep_right (Complete.trans parts (BI.sep_mono state proof))
    _ (Vault.start_pool (Vault.denote (s := resources)) ok)

theorem safeFrom (h : State) (u : resources.User) (ok : RA.valid (RA.op (authority h) u))
    (proof : Vault.userOwn (s := resources) u ⊢ₙ wp (world ρ) ⊤ e (fun v => Connectives.pure (φ v))) :
    (lang ρ).Safe e h φ :=
  adequacy (Vault.model resources) (world ρ) (initial ρ h u ok proof)

theorem totalFrom (h : State) (u : resources.User) (ok : RA.valid (RA.op (authority h) u))
    (proof : Vault.userOwn (s := resources) u ⊢ₙ twp (world ρ) ⊤ e (fun v => Connectives.pure (φ v))) :
    (lang ρ).Total e h φ :=
  total_adequacy (Vault.model resources) (world ρ) (initial ρ h u ok proof)

private theorem boot (h : State) : RA.valid (RA.op (authority h) RA.unit) := by
  rw [RA.unit_r]
  exact (component_valid (s := resources) heapName _).mpr (Heap.authority_valid h)

/-- Programs that allocate their own footprint require no initial fragments. -/
theorem safe (h : State) (proof : emp ⊢ₙ wp (world ρ) ⊤ e (fun v => Connectives.pure (φ v))) :
    (lang ρ).Safe e h φ :=
  safeFrom h RA.unit (boot h) (Complete.trans BIAffine.drop proof)

/-- Strong termination of the entire pool under every scheduling choice. -/
theorem total (h : State) (proof : emp ⊢ₙ twp (world ρ) ⊤ e (fun v => Connectives.pure (φ v))) :
    (lang ρ).Total e h φ :=
  totalFrom h RA.unit (boot h) (Complete.trans BIAffine.drop proof)

end Noel.HeapLang
