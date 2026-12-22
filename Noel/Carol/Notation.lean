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
    throwError "No program environment. Put the declaration in `library w where`, use `closed w where` for a completed judgment, or supply a generic `[c : Logic]`."
  return c

scoped macro_rules
  | `(WP $e $[@ $m]? $q:noelPost) => do specArgs (← `(@safety noel_logic%)) e m q
  | `(TWP $e $[@ $m]? $q:noelPost) => do specArgs (← `(@total noel_logic%)) e m q
  | `({ $p } $e $[@ $m]? $q:noelPost) => do specArgs (← `(@triple noel_logic% iprop($p))) e m q
  | `(TOTAL { $p } $e $[@ $m]? $q:noelPost) => do specArgs (← `(@totalTriple noel_logic% iprop($p))) e m q

end Noel.Carol.Local

namespace Noel.Carol

/-- A library law binds the hypotheses once around its entire telescope.
The abbreviation keeps the binder visible when Lean prints declarations. -/
abbrev libraryIn {L : Language} {A : Type} (w : World L A)
    (goal : [Canon.Hypotheses w] → Sort u) : Sort u :=
  ∀ [h : Canon.Hypotheses w], @goal h

/-- Select completed WP for a whole law or for one assertion in a
larger specification. Calls inside the expression use that same choice. -/
abbrev closedIn {L : Language} {A : Type} (w : World L A) {α : Sort u}
    (goal : [Canon.Hypotheses w] → α) : α :=
  @goal .closed

scoped macro "library " w:term:max " => " goal:term : term =>
  `(libraryIn $w (fun [h : Canon.Hypotheses $w] => letI := Local.ofWorld $w h; $goal))

scoped macro "closed " w:term:max " => " goal:term : term =>
  `(closedIn $w (fun [h : Canon.Hypotheses $w] => letI := Local.ofWorld $w h; $goal))

section
open Lean

/- This expansion is confined to a declaration block. It never searches
the statement for WP syntax. A callback hidden in a named predicate or
a binder receives exactly the same environment as the conclusion. -/
private meta def bindLaw (w : Term) (isClosed : Bool) (t : Term) : MacroM Term := do
  if isClosed then `(closed $w => $t) else `(library $w => $t)

private meta def bindDeclaration (w : Term) (isClosed : Bool)
    (bs : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (t proof : Term) :
    MacroM (Term × Term) := do
  -- These names are copied into both a quantifier and a lambda. Attach
  -- source information to the lambda binder only, so Lean checks actual
  -- uses in the proof instead of also linting the generated quantifier.
  let params := bs.map fun b => TSyntax.mk (ks := `Lean.Parser.Term.bracketedBinder)
    (b.raw.modifyArg 1 fun names => names.modifyArgs (·.map (·.setInfo .none)))
  let claim ← if bs.isEmpty then pure t else `(∀ $[$params:bracketedBinder]*, $t)
  let args : Array (TSyntax `Lean.Parser.Term.funBinder) := bs.map fun b => ⟨b.raw⟩
  let body ← if bs.isEmpty then pure proof else `(fun $args:funBinder* => $proof)
  -- Keep implicit binders in the supplied lambda. Without @, Lean can
  -- insert another implicit lambda in front of the local instance.
  let result ← if isClosed then
    `(@(letI : Canon.Hypotheses $w := .closed; @(letI := Local.ofWorld $w .closed; $body)))
    else
      `(fun [h : Canon.Hypotheses $w] => @(letI := Local.ofWorld $w h; $body))
  return (← bindLaw w isClosed claim, result)

private meta def lawDecl (w : Term) (isClosed : Bool) (d : TSyntax `command) :
    MacroM (TSyntax `command) := do
  match d with
  | `(command| $mods:declModifiers theorem $id:declId $[$bs:bracketedBinder]* : $t := $proof) =>
    let (law, body) ← bindDeclaration w isClosed bs t proof
    `(command| $mods:declModifiers theorem $id:declId : $law := $body)
  | `(command| $mods:declModifiers example $[$bs:bracketedBinder]* : $t := $proof) =>
    let (law, body) ← bindDeclaration w isClosed bs t proof
    `(command| $mods:declModifiers example : $law := $body)
  | `(command| $mods:declModifiers abbrev $id:declId $[$bs:bracketedBinder]* : Prop := $t) =>
    let law ← bindLaw w isClosed t
    `(command| $mods:declModifiers abbrev $id:declId $[$bs:bracketedBinder]* : Prop := $law)
  | `(command| $mods:declModifiers def $id:declId $[$bs:bracketedBinder]* : Prop := $t) =>
    let law ← bindLaw w isClosed t
    `(command| $mods:declModifiers def $id:declId $[$bs:bracketedBinder]* : Prop := $law)
  | `(command| $mods:declModifiers abbrev $id:declId $[$bs:bracketedBinder]* : $t := $b) =>
    let (ty, body) ← bindDeclaration w isClosed bs t b
    `(command| $mods:declModifiers abbrev $id:declId : $ty := $body)
  | `(command| $mods:declModifiers def $id:declId $[$bs:bracketedBinder]* : $t := $b) =>
    let (ty, body) ← bindDeclaration w isClosed bs t b
    `(command| $mods:declModifiers def $id:declId : $ty := $body)
  | _ => Macro.throwErrorAt d "expected a theorem, example, abbrev or def with an explicit type and := body"

scoped macro "library " w:term:max " where" ppLine body:(colGt command)+ : command => do
  let decls ← body.mapM fun d => lawDecl w false ⟨d.raw⟩
  return ⟨mkNullNode (decls.map (·.raw))⟩

scoped macro "closed " w:term:max " where" ppLine body:(colGt command)+ : command => do
  let decls ← body.mapM fun d => lawDecl w true ⟨d.raw⟩
  return ⟨mkNullNode (decls.map (·.raw))⟩

end

end Noel.Carol
