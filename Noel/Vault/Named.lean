import Noel.Vault.Signature
import Noel.Ghost.Agreement

/-! An operation for naming one descriptor. An agreement fragment identifies
the descriptor. The assertion it denotes is a separate resource. -/
namespace Noel.Vault.Named
open Ghost Connectives
open scoped Noel.Logic

def signature (Role : Type) : Signature := ⟨Name Role,fun _ => Unit⟩

def emit (Role D U : Type) [RA U] [InG U Role (Agreement D)] :
    Emitter (signature Role) D U :=
  fun k ds => component (Role := Role) k (Agreement.single (ds ()))

variable {B U Role : Type} {s : Signature}

def note [InSig (signature Role) s] (k : Name Role) (d : Desc B s) : Desc B s :=
  inject (signature Role) k (fun _ => d)

variable [RA B] [RA U] [InG U Role (Agreement (Desc B s))]
variable (b : Backend B s U) (k : Name Role)

abbrev names (P : Assertion (Res U)) : Assertion (Res U) :=
  someOf fun d => Connectives.pure (b.meaning d = P) ∗ₙ announce k d

theorem agree (P Q : Assertion (Res U)) :
    names b k P ∗ₙ names b k Q ⊢ₙ Connectives.pure (P = Q) := by
  refine Complete.trans (BI.some_sep _ _) (BI.some_elim ?_)
  rintro ⟨d,e⟩ r ⟨a,c,h,hd,he⟩
  have xd := BI.sep_and_affine (P := Connectives.pure (b.meaning d = P))
    (Q := announce (U := U) k d) a hd
  have xe := BI.sep_and_affine (P := Connectives.pure (b.meaning e = Q))
    (Q := announce (U := U) k e) c he
  have eq : d = e := Ghost.unique (U := U) k d e r ⟨a,c,h,xd.2,xe.2⟩
  exact Eq.trans (Eq.symm xd.1) (Eq.trans (congrArg b.meaning eq) xe.1)

end Noel.Vault.Named
