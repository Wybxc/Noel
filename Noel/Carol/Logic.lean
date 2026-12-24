import Noel.Canon.Hypotheses
import Jingle.ProofMode

/-! Two views of one program environment. Generic clients take a packed
logic. A language with a known world only needs its local assumptions. -/
namespace Noel.Carol

/-- The laws Carol uses to manipulate program specifications. Affinity
and persistence of universal families are properties of the model.
They do not change the assumptions of the WP construction. -/
class AssertionLogic (A : Type) where
  [bi : Noel.BI A]
  [persist : Persistence A]
  [basic : BasicUpdate A]
  [updates : MaskedUpdate A]
  [basicToMasked : Jingle.BIUpdateFUpdate A]
  [affine : BIAffine A]
  [families : Jingle.BI.BIPersistentlyForall A]
  [witnesses : Jingle.BI.BIPersistentlyExist A]

namespace AssertionLogic
attribute [instance_reducible] bi persist basic updates
attribute [instance] bi persist basic updates basicToMasked affine families witnesses

/- A model that already exports the individual instances needs no adapter.
Prefer a supplied dictionary or the one carried by a local logic. -/
instance (priority := low) ofInstances {A : Type} [Noel.BI A] [Persistence A]
    [BasicUpdate A] [MaskedUpdate A] [Jingle.BIUpdateFUpdate A] [BIAffine A]
    [Jingle.BI.BIPersistentlyForall A] [Jingle.BI.BIPersistentlyExist A] : AssertionLogic A := {}
end AssertionLogic

/-- Select a program environment explicitly. Raw Canon hypotheses remain
ordinary data. Semi-output indices let Lean recover the packed view, while
a concrete request still has to match its specified world. -/
class LogicFor {L : semiOutParam Language} {A : semiOutParam Type}
    (w : semiOutParam (World L A)) where
  hypotheses : Canon.Hypotheses w

attribute [reducible] LogicFor.hypotheses

abbrev LogicFor.closed {L : Language} {A : Type} {w : World L A} : LogicFor w :=
  ⟨.closed⟩

namespace Local

/-- One lexical choice for the world, the assertions and all nested calls. -/
class Logic where
  lang : Language
  carrier : Type
  [laws : AssertionLogic carrier]
  world : World lang carrier
  context : LogicFor world

abbrev Logic.hypotheses (c : Logic) := c.context.hypotheses

attribute [reducible] Logic.lang Logic.carrier Logic.world Logic.context
attribute [instance_reducible] Logic.laws
attribute [scoped instance] Logic.laws

abbrev ofWorld {L : Language} {A : Type} [AssertionLogic A]
    (w : World L A) (σ : Canon.Hypotheses w) : Logic :=
  { lang := L, carrier := A, world := w, context := ⟨σ⟩ }

/-- Recover the packed view from the chosen world. The hypotheses determine
the language and carrier before the resource instances are resolved. -/
scoped instance ambient {L : Language} {A : Type} {w : World L A}
    [h : LogicFor w] [AssertionLogic A] : Logic :=
  ofWorld w h.hypotheses

variable [c : Logic]
abbrev Assertion := c.carrier
abbrev Val := c.lang.Val
abbrev Expr := c.lang.Expr
abbrev seq [c.lang.HasSeq] (e : Expr) (k : Val → Expr) : Expr :=
  Language.HasSeq.seq (L := c.lang) e k

/-- A generic client can call a library specialized to its world. -/
scoped instance active : LogicFor c.world := c.context

private meta def ambiguousEnvironment :=
  "Ambiguous program environment. Specify the world or instance, select one with `letI`, or use `closed w => …` for completed WP."

section
open Lean Meta Elab Term

meta def programEnv (ty : Lean.Expr) : Bool :=
  ty.isAppOf ``Logic || ty.isAppOf ``LogicFor

meta def programInstance (i : LocalInstance) : Bool :=
  i.className == ``Logic || i.className == ``LogicFor

/- Both views project to a LogicFor dictionary. A fixed-world request
competes only with dictionaries for that same index. A local choice must
agree with the result Lean found, including across the two views. -/
meta def uniqueSelection (ty value : Lean.Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducibleAndInstances do
    let indexed := ty.isAppOf ``LogicFor
    let selected := if indexed then value else mkApp (mkConst ``active) value
    let mut seen := false
    for i in ((← getLocalInstances).filter programInstance).reverse do
      let ctx := if i.className == ``Logic then mkApp (mkConst ``active) i.fvar else i.fvar
      if indexed && !(← isDefEq ty (← inferType ctx)) then continue
      if seen then return false
      if (← i.fvar.fvarId!.getDecl).isLet then return ← isDefEq ctx selected
      seen := true
    return true

/- Resolve direct notation before elaborating the program and postcondition.
The printer uses the same criterion for the short form. -/
meta def resolveLogic : MetaM (Except String Lean.Expr) := do
  let some c ← synthInstance? (mkConst ``Logic) |
    return .error "No program environment. Supply [LogicFor w] or [c : Logic], or use `closed w => …` for completed WP."
  unless ← uniqueSelection (mkConst ``Logic) c do return .error ambiguousEnvironment
  return .ok c

/- Forwarding an entire polymorphic law introduces an implicit lambda.
The required result type may itself determine the missing argument.
Test unification with a fresh hole that instance search cannot fill. -/
private meta def determinedByResult (e arg ty value : Lean.Expr)
    (expected : Option Lean.Expr) : MetaM Bool := do
  let some target := expected | return false
  unless value.isFVar && target.containsFVar value.fvarId! do return false
  withNewMCtxDepth do
    let hole ← mkFreshExprMVar ty .syntheticOpaque
    let candidate := e.replace fun x => if x == arg then some hole else none
    unless ← withAssignableSyntheticOpaque (isDefEq (← inferType candidate) target) do return false
    return (← instantiateMVars hole) == value

/- Preserve other scoped elaborators for the same syntax. An extension can
decline the term, in which case Lean's usual next handler gets it. -/
private meta def nextElaborator (here : Name) : TermElab := fun stx expected => do
  let handlers := termElabAttribute.getEntries (← getEnv) stx.getKind
  let rest := (handlers.dropWhile (·.declName != here)).drop 1
  for h in rest do
    if h.declName == here then continue
    let saved ← saveState
    let result ← catchInternalId unsupportedSyntaxExceptionId
      (some <$> h.value stx expected) (fun _ => do saved.restore; return none)
    if let some e := result then return e
  throwUnsupportedSyntax

/- Check only Lean's synthesized instance arguments. A named or positional
dictionary is an ordinary term. An underscore in an instance slot still
asks Lean to choose, including in an explicit application. -/
@[scoped term_elab Lean.Parser.Term.app, scoped term_elab ident, scoped term_elab Lean.Parser.Term.proj]
meta def checkUse : TermElab := fun stx expected => do
  if ((← getLocalInstances).filter programInstance).size < 2 then throwUnsupportedSyntax
  let e ← nextElaborator decl_name% stx expected
  for arg in e.getAppArgs do
    let .mvar id := arg | continue
    let d ← id.getDecl
    let .synthetic := d.kind | continue
    let ty ← whnfR (← instantiateMVars d.type)
    unless programEnv ty do continue
    if ty.hasExprMVar then throwError ambiguousEnvironment
    let value ← instantiateMVars arg
    unless ← uniqueSelection ty value <||> determinedByResult e arg ty value expected do
      throwError ambiguousEnvironment
  return e
end

end Local
end Noel.Carol
