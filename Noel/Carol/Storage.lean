import Noel.Carol.Notation
import Noel.Vault.Invariant
import Noel.Ghost.Agreement

/-! Proof rules and display for saved predicates and invariants.
Storage inference uses the same declarations as the semantics. -/
namespace Noel.Carol
open Jingle.Std
variable {s : Ghost.Signature}

scoped instance persistentInv (N : Namespace) (P : iProp s) :
    Jingle.BI.Persistent (inv N P) :=
  ⟨Complete.trans (inv_persist N P) BI.and_elim_r⟩

open Ghost
scoped instance persistentSaved {R I : Type} [InG s R (Saved I)]
    (γ : Name R) (P : I → iProp s) : Jingle.BI.Persistent (savedPred γ P) :=
  ⟨Complete.trans (savedPred_persist γ P) BI.and_elim_r⟩

open Jingle.ProofMode Jingle.BI

scoped instance combineUpdates : Jingle.BIUpdateFUpdate (iProp s) :=
  ⟨basic_to_shift⟩

scoped instance invNamespace (N : Namespace) (P : iProp s) : IntoInv (inv N P) N := {}

set_option synthInstance.checkSynthOrder false in
scoped instance accessInv (N : Namespace) (P : iProp s) (E : CoPset) :
    IntoAcc (X := Unit) (inv N P) (nclose N ⊆ E) iprop(True)
      (MaskedUpdate.shift E (E \ nclose N)) (MaskedUpdate.shift (E \ nclose N) E)
      (fun _ => P) (fun _ => P) (fun _ => none) where
  into_acc := by
    intro sub
    dsimp only [accessor, Option.getD]
    iintro H _
    imod (inv_open sub P) $$ H with ⟨HP,Hclose⟩
    imodintro
    iexists ()
    iframe

/- Print the arity-zero form only for the empty family inserted by `own`.
Keep all arguments to operations with assertion positions. -/
section
open Lean PrettyPrinter.Delaborator SubExpr Ghost

@[scoped delab app.Noel.Ghost.own]
meta def printOwn : Delab := do
  guard !(← getPPOption pp.explicit.get)
  let e ← getExpr
  guard (e.getAppNumArgs == 7 && e.appArg!.isAppOf ``Empty.elim)
  let f ← withNaryFn delabConst
  let γ ← withNaryArg 4 delab
  let x ← withNaryArg 5 delab
  `($f $γ $x)

@[scoped delab app.Noel.Ghost.InG]
meta def printMembership : Delab := do
  guard !(← getPPOption pp.explicit.get)
  let e ← getExpr
  guard (e.getAppNumArgs == 3 && e.appArg!.isAppOf ``Signature.plain)
  let f ← withNaryFn delabConst
  let s ← withNaryArg 0 delab
  let R ← withNaryArg 1 delab
  let M ← withAppArg <| withNaryArg 0 delab
  `($f $s $R $M)

namespace Local

/- A storage argument expects an assertion. Keep the ordinary application
printer for the other arguments, implicit parameters and default support. -/
@[scoped delab app.Noel.inv, scoped delab app.Noel.Storable,
  scoped delab app.Noel.Ghost.saved, scoped delab app.Noel.Ghost.savedPred,
  scoped delab app.Noel.Ghost.own]
meta def printStorage : Delab := whenPPOption getPPNotation do
  guard !(← getPPOption pp.explicit.get)
  let e ← getExpr
  guard (!(e.isAppOf ``Ghost.own) ||
    (e.getAppNumArgs == 7 && !e.appArg!.isAppOf ``Empty.elim))
  let `($f $args*) ← delabApp | failure
  let args ← args.mapIdxM fun i a => do
    if !e.isAppOf ``Storable && i + 1 != args.size then return a
    match (a : Term) with
    | `(fun $x:ident => $b) => `(fun $x => $(← assertionSyntax b))
    | _ => assertionSyntax a
  `($f $args*)

end Local

end
end Noel.Carol
