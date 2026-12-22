import Noel.Vault.Signature
import Noel.Ghost.Agreement

/-! A third extension. The endpoints are descriptors of the source and
target of a transition. A receipt fixes both, without supplying either. -/
namespace Noel.Registry.Transition

open Ghost
open Vault (Signature Desc Emitter Backend InSig inject combine readInject)

inductive Key
def syntaxOf : Signature := ⟨Name Key, fun _ => Bool⟩

def edge {B : Type} {s : Signature} [InSig syntaxOf s]
    (k : Name Key) (src dst : Desc B s) : Desc B s :=
  inject syntaxOf k (fun (which : Bool) => if which then dst else src)

def emit (D U : Type) [RA U] [InG U Key (Agreement (D × D))] : Emitter syntaxOf D U :=
  fun k ds => InG.route (Role := Key) |>.put
    (Bank.single (Name.index (Role := Key) k) (Agreement.single (ds false, ds true)))

end Noel.Registry.Transition
