import Noel.Core.BI
import Noel.Carol.Bridge

/-! The proof-mode adapter works for every native model with persistence.
In every concrete resource model one can also refute unrestricted Löb. -/
namespace Noel.Tests.BI
open Iris.BI Noel.Carol

theorem swap {A : Type} [Noel.BI A] [Persistence A] (P Q : A) :
    P ∗ Q ⊢ Q ∗ P := by
  iintro ⟨HP, HQ⟩
  fail_if_success iloeb as IH
  iframe

theorem noLoeb {R : Type} [RA R] : ¬ BILoeb (Assertion R) := by
  intro h
  exact h.loeb_weak (P := Connectives.pure False) Complete.refl ⟨RA.unit,RA.unit_ok⟩ trivial

example {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
    (E F : CoPset) (P R : A) : (|={E,F}=> P) ∗ R ⊢ |={E,F}=> P ∗ R := by
  iintro ⟨HP, HR⟩
  imod HP with HP
  imodintro
  iframe

end Noel.Tests.BI
