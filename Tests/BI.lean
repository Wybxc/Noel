import Noel.Core.BI
import Noel.Core.Mask
import Jingle.ProofMode.Tactics.Loeb

/-! A complete BI can use spatial proof mode without persistence.
In every concrete resource model one can also refute unrestricted Löb. -/
namespace Noel.Tests.BI
open Jingle.BI Jingle.Std

theorem swap {A : Type} [Noel.BI A] (P Q : A) :
    P ∗ Q ⊢ Q ∗ P := by
  iintro ⟨HP, HQ⟩
  fail_if_success iloeb as IH
  iframe

theorem noLoeb {R : Type} [RA R] : ¬ ∀ P : Assertion R, (P ⊢ P) → (True ⊢ P) := by
  intro h
  exact h (Connectives.pure False) Complete.refl ⟨RA.unit,RA.unit_ok⟩ trivial

theorem update {A : Type} [Noel.BI A] [BasicUpdate A] (P Q : A) :
    (|==> P) ∗ Q ⊢ |==> (P ∗ Q) := by
  iintro ⟨HP,HQ⟩
  imod HP with HP
  imodintro
  iframe

theorem masked {A : Type} [Noel.BI A] [MaskedUpdate A]
    (E F : CoPset) (P R : A) : (|={E,F}=> P) ∗ R ⊢ |={E,F}=> P ∗ R := by
  iintro ⟨HP, HR⟩
  imod HP with HP
  imodintro
  iframe

end Noel.Tests.BI
