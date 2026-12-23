import Jingle.BI.DerivedLaws

/-! A complete order for recursion, a closed monoidal structure for separation,
and independent capabilities for persistence, weakening and updates. -/
namespace Noel

/- The core and the proof mode share these exact declarations. -/
export Jingle (OrderOps Connectives Equivalent all someOf Persistence box BasicUpdate)
namespace OrderOps
export Jingle.OrderOps (entails)
export Jingle.Quantifiers (meet join)
end OrderOps
namespace Connectives
export Jingle.Connectives (emp pure and or imp sep wand)
end Connectives
namespace Persistence
export Jingle.Persistence (keep mono idem unit conj absorb split)
end Persistence
namespace BasicUpdate
export Jingle.BasicUpdate (upd intro mono trans frame_right)
end BasicUpdate

open OrderOps
namespace Logic
scoped infix:26 " ⊢ₙ " => OrderOps.entails
end Logic
open scoped Logic

namespace Logic
scoped infix:26 " ⊣⊢ₙ " => Equivalent
end Logic

/-- The order used by fixed points also identifies equivalent assertions. -/
class Complete (A : Type) extends Jingle.Entailment A, Jingle.Quantifiers A where
  antisymm {P Q : A} : (P ⊢ₙ Q) → (Q ⊢ₙ P) → P = Q

namespace Complete
export Jingle.Entailment (refl trans)
export Jingle.Quantifiers (meet_spec join_spec)
end Complete

instance extensional {A : Type} [Complete A] : Jingle.Extensional A :=
  ⟨Complete.antisymm⟩

namespace Logic
scoped macro:36 p:term:37 " ∗ₙ " q:term:36 : term => ``(Connectives.sep $p $q)
scoped macro:33 p:term:34 " ∧ₙ " q:term:33 : term => ``(Connectives.and $p $q)
scoped macro:31 p:term:32 " ∨ₙ " q:term:31 : term => ``(Connectives.or $p $q)
scoped macro:28 p:term:29 " →ₙ " q:term:28 : term => ``(Connectives.imp $p $q)
scoped macro:27 p:term:28 " -∗ₙ " q:term:27 : term => ``(Connectives.wand $p $q)
end Logic

/-- Noel requires the extensional order used by the fixed points.
Jingle supplies the propositional BI and a separate quantifier interface. -/
class BI (A : Type) extends Jingle.BI A, Complete A

/- These are exports of the original declarations. In particular, order laws
   can be used while constructing a BI, before its connectives are available. -/
namespace BI
export Jingle.BI
  (entails_refl entails_trans equiv_iff
   sForall_intro sForall_elim sExists_intro sExists_elim
   forall_intro forall_elim forall_mono exists_intro exists_intro_trans exists_elim
   pure_spec pure_intro pure_elim' pure_elim pure_elim_left pure_mono pure_emp
   pure_imp_intro pure_imp_elim false_elim
   and_spec and_intro and_elim_l and_elim_r and_mono_left and_mono_right
   and_exists_left and_exists_right
   or_spec or_elim or_intro_l or_intro_r or_intro_left_trans or_intro_right_trans
   imp_adj imp_intro imp_elim imp_mono_right
   emp_sep sep_emp sep_symm sep_assoc_l sep_comm sep_assoc
   sep_left_comm sep_right_comm sep_sep_sep_comm
   sep_mono sep_mono_left sep_mono_right sep_elim_left sep_elim_right
   sep_and sep_or_left sep_or_right sep_exists_left sep_exists_right
   wand_adj wand_intro wand_elim wand_elim_left wand_elim_right wand_mono_right
   entails_wand_emp wandIff wandIff_refl wandIff_equiv wandIff_sym
   persistently_sep_mpr persistently_wand persistently_of_intuitionistically
   persistently_and_intuitionistically_sep_left and_sep_intuitionistically
   intuitionistically_mono intuitionistically_emp intuitionistically_sep_mpr
   intuitionistically_into_persistently intuitionistically_intro_intuitionistically
   intuitionistically_elim intuitionistically_sep_idem intuitionistically_idem)
end BI

export Jingle (BIAffine)
namespace BIAffine
export Jingle.BIAffine (drop)
end BIAffine

/- Lean's AC normalizer rewrites by equality. Noel's complete order provides
   the extensionality needed to turn Jingle's equivalences into equalities. -/
instance sepAssociative (A : Type) [BI A] :
    Std.Associative (fun P Q : A => Connectives.sep P Q) where
  assoc := fun _ _ _ => BI.sep_assoc.to_eq

instance sepCommutative (A : Type) [BI A] :
    Std.Commutative (fun P Q : A => Connectives.sep P Q) where
  comm := fun _ _ => BI.sep_comm.to_eq

end Noel
