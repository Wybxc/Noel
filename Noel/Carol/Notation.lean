import Noel.Carol.Application

/-! Client notation in ordinary Lean declarations. A postcondition without
a binder ignores the result. All four forms use the same mask and post syntax. -/
namespace Noel.Carol.Local
open Iris.BI Iris.Std

/- These connectives have an unambiguous meaning in this scope.
Leave the embedded program and pure predicates to Lean. -/
scoped macro_rules
  | `(□ $P) => `(iprop(□ $P))
  | `($P ∗ $Q) => `(iprop($P ∗ $Q))
  | `($P -∗ $Q) => `(iprop($P -∗ $Q))
  | `(⌜$p⌝) => `(iprop(⌜$p⌝))
  | `(|==> $P) => `(iprop(|==> $P))
  | `(|={$E}=> $P) => `(iprop(|={$E}=> $P))
  | `(|={$E,$F}=> $P) => `(iprop(|={$E,$F}=> $P))

section
open Lean Elab Term
/- Overloaded binders use the expected type. A Lean Prop keeps its
ordinary interpretation even in the same section. -/
private meta def isAssertionType (ty? : Option Lean.Expr) : TermElabM Bool := do
  let some ty := ty? | return false
  let ty ← instantiateMVars ty
  if ty.isAppOf ``Assertion then return true
  -- A language often gives its carrier a concrete name (e.g. PropS).
  -- An unknown signature in a known assertion type is harmless. A bare
  -- variable, a Prop or a type signature must keep the ordinary reading.
  if ty.isSort || ty.getAppFn.isMVar then return false
  -- A resource-only library can have a BI without a program or a world.
  -- Scope the search so recognition cannot solve the caller's metavariables.
  Meta.withNewMCtxDepth do
    unless ← Meta.isDefEq (← Meta.inferType ty) (mkSort 1) do return false
    return (← Meta.synthInstance? (mkApp (mkConst ``Noel.BI) ty)).isSome

@[scoped term_elab Lean.Parser.Term.«forall», scoped term_elab Lean.Parser.Term.arrow]
meta def elabSharedBinder : TermElab := fun stx ty? => do
  unless ← isAssertionType ty? do throwUnsupportedSyntax
  let term : Term := ⟨stx⟩
  elabTerm (← `(iprop($term))) ty?

scoped elab "noel_choice% " obj:term:max ordinary:term:max : term <= ty => do
  elabTerm (if ← isAssertionType ty then obj else ordinary) ty

scoped macro_rules
  | `($P ∧ $Q) => `(noel_choice% iprop($P ∧ $Q) (And $P $Q))
  | `($P ∨ $Q) => `(noel_choice% iprop($P ∨ $Q) (Or $P $Q))
  | `($P ==∗ $Q) => `(noel_choice% iprop($P ==∗ $Q) (⊢ $P ==∗ $Q))
  | `($P ={$E}=∗ $Q) => `(noel_choice% iprop($P ={$E}=∗ $Q) (⊢ $P ={$E}=∗ $Q))
  | `($P ={$E,$F}=∗ $Q) => `(noel_choice% iprop($P ={$E,$F}=∗ $Q) (⊢ $P ={$E,$F}=∗ $Q))
  | `(¬$P) => `(noel_choice% iprop(¬$P) (Not $P))
end

variable [c : Logic]

abbrev safety (E : CoPset) (e : Expr) (q : Val → Assertion) : Assertion :=
  c.hypotheses.judges E e q

abbrev total (E : CoPset) (e : Expr) (q : Val → Assertion) : Assertion :=
  twp c.world E e q

abbrev triple (p : Assertion) (E : CoPset) (e : Expr) (q : Val → Assertion) : Assertion :=
  iprop(p -∗ safety E e q)

abbrev totalTriple (p : Assertion) (E : CoPset) (e : Expr) (q : Val → Assertion) : Assertion :=
  iprop(p -∗ total E e q)

/- An application argument has higher priority. In particular, the
three arguments in k {1} 2 {3} keep their ordinary Lean reading. -/
declare_syntax_cat noelPost
syntax "{ " ident " => " term " }" : noelPost
syntax "{ " term " }" : noelPost
scoped syntax:90 "WP " term:max (" @ " term:max)? ppSpace noelPost : term
scoped syntax:90 "TWP " term:max (" @ " term:max)? ppSpace noelPost : term
scoped syntax:90 "{ " term " } " term:max (" @ " term:max)? ppSpace noelPost : term
scoped syntax:90 "TOTAL " "{ " term " } " term:max (" @ " term:max)? ppSpace noelPost : term

open Lean in
private meta def specArgs (head e : Term) (mask : Option Term)
    (post : TSyntax `noelPost) : MacroM Term := do
  let E ← match mask with
    | some m => pure m
    | none => `(⊤)
  match post with
  | `(noelPost| { $v:ident => $q }) => `($head $E program($e) (fun $v => iprop($q)))
  | `(noelPost| { $q }) => `($head $E program($e) (fun _result => iprop($q)))
  | _ => Macro.throwUnsupported

private meta def ambiguousEnvironment :=
  "Ambiguous program environment. Keep one [LogicFor w] or [c : Logic] in scope, or select completed WP with `closed w => …`."

/- Resolve the environment before checking the operands. Otherwise the
outer types of e and p can force the previous assumptions inside a nested letI. -/
open Lean in
scoped elab "noel_logic%" : term => do
  let some c ← Meta.synthInstance? (mkConst ``Logic) |
    throwError "No program environment. Supply [LogicFor w] or [c : Logic], or use `closed w => …` for completed WP."
  -- A nested closed term introduces an explicit pair of matching local
  -- definitions. Otherwise two section instances must never select a WP
  -- by the order of their binders.
  let mut chosen := false
  for inst in (← Meta.getLocalInstances).reverse do
    unless inst.className == ``LogicFor || inst.className == ``Logic do continue
    let decl ← inst.fvar.fvarId!.getDecl
    if decl.isLet && !chosen && (inst.fvar == c || c.getAppArgs.contains inst.fvar) then break
    if chosen then
      throwError ambiguousEnvironment
    chosen := true
  return c

scoped macro_rules
  | `(WP $e $[@ $m]? $q:noelPost) => do specArgs (← `(@safety noel_logic%)) e m q
  | `(TWP $e $[@ $m]? $q:noelPost) => do specArgs (← `(@total noel_logic%)) e m q
  | `({ $p } $e $[@ $m]? $q:noelPost) => do specArgs (← `(@triple noel_logic% iprop($p))) e m q
  | `(TOTAL { $p } $e $[@ $m]? $q:noelPost) => do specArgs (← `(@totalTriple noel_logic% iprop($p))) e m q

/- Named predicates can hide the entire specification. Inspect only
ordinary applications that Lean elaborated with an implicit program
instance. This diagnostic neither rewrites declarations nor changes search.
An explicit @-application, named dictionary or projection selects its input. -/
section
open Lean Elab Command Meta
private meta def isProgramEnv (ty : Lean.Expr) : Bool :=
  ty.isAppOf ``Logic || ty.isAppOf ``LogicFor

private meta def ambiguousCall (i : TermInfo) : MetaM Bool := do
  let e ← instantiateMVars i.expr
  if let some fn := e.getAppFn.constName? then
    if (← getEnv).isProjectionFn fn &&
        (fn.getPrefix == ``Logic || fn.getPrefix == ``LogicFor) then return false
  let envs ← i.lctx.foldlM (init := #[]) fun ds d => do
    let ty ← instantiateMVars d.type
    return if isProgramEnv ty then ds.push (d, ty) else ds
  if envs.size < 2 then return false
  let some (last, _) := envs.back? | return false
  let mut ty ← inferType e.getAppFn
  for arg in e.getAppArgs do
    let .forallE name _ body bi := ty | break
    ty := body
    unless bi.isInstImplicit do continue
    if i.stx[1].getArgs.any (fun stx =>
        stx.isOfKind ``Lean.Parser.Term.namedArgument && stx[1].getId == name) then continue
    let a := arg.consumeMData
    if a.isAppOf ``ambient then
      if last.isLet && a.getAppArgs.contains last.toExpr then continue
      return true
    unless a.isFVar do continue
    let some (_, argTy) := envs.find? (fun p => p.1.toExpr == a) | continue
    if argTy.isAppOf ``Logic then
      if last.isLet && last.toExpr == a then continue
      return true
    -- An indexed call with a fixed world does not depend on the order
    -- of instances for other worlds. Only matching indices compete.
    if last.isLet then continue
    for (d, other) in envs do
      if d.toExpr == a then continue
      let otherTy := if other.isAppOf ``Logic then
        mkApp3 (mkConst ``LogicFor) (mkApp (mkConst ``Logic.lang) d.toExpr)
          (mkApp (mkConst ``Logic.carrier) d.toExpr) (mkApp (mkConst ``Logic.world) d.toExpr)
      else other
      if ← isDefEq argTy otherTy then return true
  return false

initialize addLinter {
  name := `Noel.Carol.Local.implicitEnvironment
  run := fun _ => do
    if (← get).messages.hasErrors || !(← getEnv).contains ``LogicFor then return
    for tree in ← getInfoTrees do
      tree.visitM' (m := CommandElabM) (fun ctx info _ => do
        let .ofTermInfo i := info | return true
        if i.isBinder || !i.expr.isApp || !(i.stx.isIdent || i.stx.isOfKind ``Lean.Parser.Term.app)
            || i.stx[0].isOfKind ``Lean.Parser.Term.explicit then return true
        if (← get).messages.hasErrors then return false
        -- Most terms have at most one choice. Avoid starting MetaM for them.
        if (i.lctx.foldl (init := 0) fun n d => if isProgramEnv d.type then n + 1 else n) < 2 then
          return true
        if ← ctx.runMetaM i.lctx (ambiguousCall i) then
          logErrorAt i.stx ambiguousEnvironment
          return false
        return true) (fun _ _ _ _ => return)
}
end

end Noel.Carol.Local

namespace Noel.Carol

/-- Select completed WP for a whole law or for one assertion in a
larger specification. Calls inside the expression use that same choice. -/
abbrev closedIn {L : Language} {A : Type} (w : World L A) {α : Sort u}
    (goal : [LogicFor w] → α) : α :=
  let h : LogicFor w := .closed
  @goal h

scoped macro "closed " w:term:max " => " goal:term : term =>
  `(closedIn $w (fun [h : LogicFor $w] => letI := Local.ofWorld $w h.hypotheses; $goal))

end Noel.Carol
