import Noel.Carol.Bridge
import Noel.Vault.Invariant
import Noel.Ghost.Agreement

/-! Storage inference for the heads that IPM elaborates. These instances
are views of the same native proofs, scoped to Carol. Abstract program
clients can use Carol without importing any storage implementation. -/
namespace Noel.Carol
open Iris.Std
variable {s : Ghost.Signature}

scoped instance storedPure (p : Prop) : Storable (s := s) iprop(⌜p⌝) := Vault.storePure p
scoped instance storedEmp : Storable (s := s) iprop(emp) := Vault.storeEmp
scoped instance storedAnd {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable iprop(P ∧ Q) H := Vault.storeAnd (P := P) (Q := Q)
scoped instance storedOr {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable iprop(P ∨ Q) H := Vault.storeOr (P := P) (Q := Q)
scoped instance storedSep {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable iprop(P ∗ Q) H := Vault.storeSep (P := P) (Q := Q)
scoped instance storedWand {P Q H : iProp s} [Storable P H] [Storable Q H] :
    Storable iprop(P -∗ Q) H := Vault.storeWand (P := P) (Q := Q)
scoped instance storedBox {P H : iProp s} [Storable P H] :
    Storable iprop(□ P) H := Vault.storeBox (P := P)
scoped instance storedAll {P : Nat → iProp s} {H : iProp s} [∀ n, Storable (P n) H] :
    Storable iprop(∀ n, P n) H := Vault.storeAll (P := P)
scoped instance storedExists {P : Nat → iProp s} {H : iProp s} [∀ n, Storable (P n) H] :
    Storable iprop(∃ n, P n) H := Vault.storeEx (P := P)

scoped instance storedFromBox (P : iProp s) :
    Storable iprop(□ P) iprop(□ P) := Vault.fromBox P
scoped instance storedFromSep {P Q H K : iProp s} [Storable P H] [Storable Q K] :
    Storable iprop(P ∗ Q) iprop(H ∗ K) := Vault.fromSep (P := P) (Q := Q) (H := H) (K := K)
scoped instance storedFromAnd {P Q H K : iProp s} [Storable P H] [Storable Q K] :
    Storable iprop(P ∧ Q) iprop(H ∧ K) := Vault.fromAnd (P := P) (Q := Q) (H := H) (K := K)

scoped instance storedFromAll {P H : Nat → iProp s} [∀ n, Storable (P n) (H n)] :
    Storable iprop(∀ n, P n) iprop(∀ n, H n) := Vault.fromAll (P := P) (H := H)
scoped instance storedFromAllEx {P H : Nat → iProp s} [∀ n, Storable (P n) (H n)] :
    Storable iprop(∃ n, P n) iprop(∀ n, H n) := Vault.fromAllEx (P := P) (H := H)

scoped instance persistentInv (N : Namespace) (P : iProp s) :
    Iris.BI.Persistent (inv N P) :=
  ⟨Complete.trans (inv_persist N P) BI.and_elim_r⟩

open Ghost
scoped instance persistentSaved {R I : Type} [InG s R (Saved I)]
    (γ : Name R) (P : I → iProp s) : Iris.BI.Persistent (savedPred γ P) :=
  ⟨Complete.trans (savedPred_persist γ P) BI.and_elim_r⟩

open Iris.ProofMode Iris.BI

scoped instance combineUpdates : Iris.BIUpdateFUpdate (iProp s) :=
  ⟨basic_to_shift⟩

scoped instance invNamespace (N : Namespace) (P : iProp s) : IntoInv (inv N P) N := {}

set_option synthInstance.checkSynthOrder false in
scoped instance accessInv (N : Namespace) (P : iProp s) (E : CoPset) :
    IntoAcc (X := Unit) (inv N P) (nclose N ⊆ E) iprop(True)
      (Iris.fupd E (E \ nclose N)) (Iris.fupd (E \ nclose N) E)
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
