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

/- A named predicate can hide the entire judgment. Reject a second
ambient parameter at its binder, independently of how the body uses it.
Deliberate local definitions (including `closed`) have lexical scope. -/
section
open Lean Elab Command

private meta def isEnvironment (d : LocalDecl) : Bool :=
  !d.isLet && (d.type.isAppOf ``Logic || d.type.isAppOf ``LogicFor)

private meta def secondEnvironment : Info → Bool
  | .ofTermInfo i => Id.run do
    unless i.isBinder && i.expr.isFVar do return false
    let some d := i.lctx.find? i.expr.fvarId! | return false
    return isEnvironment d && i.lctx.any (fun p => p.index < d.index && isEnvironment p)
  | _ => false

initialize addLinter {
  name := `Noel.Carol.Local.singleEnvironment
  run := fun _ => do
    if (← get).messages.hasErrors || !(← getEnv).contains ``LogicFor then return
    for tree in ← getInfoTrees do
      if let some (.ofTermInfo i) := tree.findInfo? secondEnvironment then
        logErrorAt i.stx ambiguousEnvironment
        return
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
