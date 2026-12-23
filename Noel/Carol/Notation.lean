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

/- Resolve the environment before checking the operands. Otherwise the
outer types of e and p can force the previous assumptions inside a nested letI. -/
open Lean in
scoped elab "noel_logic%" : term => do
  let some c ← Meta.synthInstance? (mkConst ``Logic) |
    throwError "No program environment. Supply [LogicFor w] or [c : Logic], or use `closed w => …` for completed WP."
  -- A local packed instance wins over a derived one in Lean. Reject a
  -- competing section parameter instead of splitting calls and notation.
  if c.isFVar then
    for inst in (← Meta.getLocalInstances).reverse do
      unless inst.className == ``Canon.Hypotheses do continue
      let decl ← inst.fvar.fvarId!.getDecl
      unless decl.binderInfo.isInstImplicit || decl.isLet do continue
      let h := mkApp (mkConst ``Logic.hypotheses) c
      unless ← Meta.withNewMCtxDepth <| Meta.isDefEq h inst.fvar do
        throwError "Conflicting program environments. Use one of [c : Logic] and [LogicFor w] in this scope."
      break
  return c

scoped macro_rules
  | `(WP $e $[@ $m]? $q:noelPost) => do specArgs (← `(@safety noel_logic%)) e m q
  | `(TWP $e $[@ $m]? $q:noelPost) => do specArgs (← `(@total noel_logic%)) e m q
  | `({ $p } $e $[@ $m]? $q:noelPost) => do specArgs (← `(@triple noel_logic% iprop($p))) e m q
  | `(TOTAL { $p } $e $[@ $m]? $q:noelPost) => do specArgs (← `(@totalTriple noel_logic% iprop($p))) e m q

end Noel.Carol.Local

namespace Noel.Carol

/-- Select completed WP for a whole law or for one assertion in a
larger specification. Calls inside the expression use that same choice. -/
abbrev closedIn {L : Language} {A : Type} (w : World L A) {α : Sort u}
    (goal : [LogicFor w] → α) : α :=
  let h : LogicFor w := .closed
  @goal h

scoped macro "closed " w:term:max " => " goal:term : term =>
  `(closedIn $w (fun [h : LogicFor $w] => letI := Local.ofWorld $w h; $goal))

end Noel.Carol
