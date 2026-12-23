import Noel.Core.BI
import Noel.Core.Mask
import Jingle.ProofMode.Tactics.Loeb

/-! A complete BI can use spatial proof mode without persistence.
In every concrete resource model one can also refute unrestricted Löb. -/
namespace Noel.Tests.BI
open Jingle.BI Jingle.Std

/- Check the heads of operations and laws. Name equality also rejects wrappers
   that prove the same theorem by applying Jingle's proof. -/
run_cmd do
  for (core, shared) in #[
      (``Noel.OrderOps.entails, ``Jingle.OrderOps.entails),
      (``Noel.Connectives.sep, ``Jingle.Connectives.sep),
      (``Noel.Connectives.wand, ``Jingle.Connectives.wand),
      (``Noel.Connectives.pure, ``Jingle.Connectives.pure),
      (``Noel.Persistence.keep, ``Jingle.Persistence.keep),
      (``Noel.box, ``Jingle.box),
      (``Noel.all, ``Jingle.all),
      (``Noel.someOf, ``Jingle.someOf),
      (``Noel.BasicUpdate.upd, ``Jingle.BasicUpdate.upd),
      (``Noel.MaskedUpdate.shift, ``Jingle.MaskedUpdate.shift),
      (``Noel.BI.equiv_iff, ``Jingle.BI.equiv_iff),
      (``Noel.BI.forall_intro, ``Jingle.BI.forall_intro),
      (``Noel.BI.exists_elim, ``Jingle.BI.exists_elim),
      (``Noel.BI.pure_imp_intro, ``Jingle.BI.pure_imp_intro),
      (``Noel.BI.sep_mono, ``Jingle.BI.sep_mono),
      (``Noel.BI.wandIff, ``Jingle.BI.wandIff),
      (``Noel.BI.intuitionistically_elim, ``Jingle.BI.intuitionistically_elim),
      (``Noel.BI.fupd_intro, ``Jingle.fupd_intro),
      (``Noel.BI.fupd_reserve, ``Jingle.fupd_reserve)] do
    unless core == shared do throwError "Expected {shared}, found {core}"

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
