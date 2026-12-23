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
  -- A language often gives its carrier a concrete name (e.g. PropH).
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
  "Ambiguous program environment. Specify the world or instance, select one with `letI`, or use `closed w => …` for completed WP."

/- Resolve the environment before checking the operands. Otherwise the
outer types of e and p can force the previous assumptions inside a nested letI. -/
open Lean in
meta def resolveLogic : MetaM (Except String Lean.Expr) := do
  let some c ← Meta.synthInstance? (mkConst ``Logic) |
    return .error "No program environment. Supply [LogicFor w] or [c : Logic], or use `closed w => …` for completed WP."
  -- A nested closed term introduces an explicit pair of matching local
  -- definitions. Otherwise two section instances must never select a WP
  -- by the order of their binders.
  let mut chosen := false
  for inst in (← Meta.getLocalInstances).reverse do
    unless inst.className == ``LogicFor || inst.className == ``Logic do continue
    let decl ← inst.fvar.fvarId!.getDecl
    if decl.isLet && !chosen && (inst.fvar == c || c.getAppArgs.contains inst.fvar) then break
    if chosen then return .error ambiguousEnvironment
    chosen := true
  return .ok c

scoped elab "noel_logic%" : term => do
  match ← resolveLogic with
  | .ok c => return c
  | .error msg => throwError msg

scoped macro_rules
  | `(WP $e $[@ $m]? $q:noelPost) => do specArgs (← `(@safety noel_logic%)) e m q
  | `(TWP $e $[@ $m]? $q:noelPost) => do specArgs (← `(@total noel_logic%)) e m q
  | `({ $p } $e $[@ $m]? $q:noelPost) => do specArgs (← `(@triple noel_logic% iprop($p))) e m q
  | `(TOTAL { $p } $e $[@ $m]? $q:noelPost) => do specArgs (← `(@totalTriple noel_logic% iprop($p))) e m q

/- A predicate can hide the whole judgment. Check the instance Lean
actually inserted at a call, never the mere presence of two binders.
Explicit arguments and local selections are intentional. -/
section
open Lean Elab Command Meta

meta def programEnv (ty : Lean.Expr) : Bool :=
  ty.isAppOf ``Logic || ty.isAppOf ``LogicFor

private meta def ambiguousCall (i : TermInfo) (envs : Array LocalDecl) : MetaM Bool := do
  let e ← instantiateMVars i.expr
  let fn := e.getAppFn
  if let some n := fn.constName? then
    if (n.getPrefix == ``Logic || n.getPrefix == ``LogicFor) &&
        (← getEnv).isProjectionFn n then return false
  let mut ty ← inferType fn
  for a in e.getAppArgs do
    let .forallE name domain body bi := ty | break
    ty := body
    unless bi.isInstImplicit && programEnv domain do continue
    if i.stx[1].getArgs.any (fun arg =>
        arg.isOfKind ``Lean.Parser.Term.namedArgument && arg[1].getId == name) then continue
    let arg := a.consumeMData
    let some selected := envs.find? fun d =>
      arg == d.toExpr || ((arg.isAppOf ``ambient || arg.isAppOf ``active) &&
        arg.getAppArgs.contains d.toExpr) | continue
    if selected.isLet then continue
    if domain.isAppOf ``Logic then return true
    -- Fixed-world predicates can coexist. Only the same index competes.
    let requested ← inferType arg
    for other in envs do
      if other.fvarId == selected.fvarId then continue
      let candidate ← if other.type.isAppOf ``Logic then
        inferType (mkApp (mkConst ``active) other.toExpr)
      else pure other.type
      if ← withReducibleAndInstances (isDefEq requested candidate) then return true
  return false

initialize addLinter {
  name := `Noel.Carol.Local.implicitEnvironment
  run := fun _ => do
    if (← get).messages.hasErrors then return
    for tree in ← getInfoTrees do
      tree.visitM' (m := CommandElabM) (fun ctx info _ => do
        let .ofTermInfo i := info | return true
        if i.isBinder || !i.expr.isApp || !(i.stx.isIdent || i.stx.isOfKind ``Lean.Parser.Term.app)
            || i.stx[0].isOfKind ``Lean.Parser.Term.explicit then return true
        -- Only run with the scoped bridge active, including local 'open … in'.
        unless isInstanceCore ctx.env ``ambient do return true
        let envs := i.lctx.foldl (init := #[]) fun ds d =>
          if programEnv d.type then ds.push d else ds
        if envs.size < 2 || envs.all (·.isLet) || (← get).messages.hasErrors then return true
        if ← ctx.runMetaM i.lctx (ambiguousCall i envs) then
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
    (goal : Canon.Hypotheses w → α) : α :=
  let σ : Canon.Hypotheses w := .closed
  goal σ

scoped macro "closed " w:term:max " => " goal:term : term =>
  `(closedIn $w (fun σ => letI : LogicFor $w := ⟨σ⟩; letI := Local.ofWorld $w σ; $goal))

end Noel.Carol
