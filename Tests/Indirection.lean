import Noel.Carol.Storage
import Noel.Carol.Notation

/-! Names depend only on the semantic argument and the chosen bank. -/
namespace Noel.Tests.Indirection
open Jingle.BI Jingle.Std Noel.Carol Ghost
open scoped Carol.Local Noel.Logic

variable {s : Signature} {R K M : Type} [RA M] [InG s R M] [InG s K (Saved Nat)]

theorem savedContract (k : Name K) (γ : Name R) (tag : Nat) (a : Nat → M) :
    (emp : iProp s) ⊢ |==> ∃ h : Name K, savedPred h
      (fun n => ⌜n = tag⌝ ∗ own γ (a n) ∗ savedPred k (fun _ => own γ (a n))) := by
  apply savedPred_alloc K

theorem subst {Γ Δ : Type} (f : Δ → Γ) (name : Γ → Name K)
    (P : Fiber.Pred (Γ × Nat) (iProp s)) :
    Fiber.pull f (fun x => savedPred (name x) (fun n => P (x,n))) =
      fun y => savedPred (name (f y))
        (fun n => Fiber.pull (Fiber.extend f) P (y,n)) := rfl

theorem rewriteSaved (k : Name K) (P Q : Nat → iProp s) (h : ∀ n, P n ⊣⊢ₙ Q n) :
    savedPred k P = savedPred k Q :=
  congrArg (savedPred k) (funext fun n => Noel.BI.equiv_iff.mpr (h n))

/-- The choice is extensional, even when distinct codes have the same meaning. -/
theorem differentSyntax (s : Signature) :
    let p : Vault.Formula s := .pure True
    p ≠ .conj p p ∧ Vault.denote p = Vault.denote (.conj p p) := by
  intro p
  constructor
  · intro h; cases h
  exact Complete.antisymm (Noel.BI.and_intro Complete.refl Complete.refl) Noel.BI.and_elim_l

end Noel.Tests.Indirection
