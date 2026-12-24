import Noel.Carol.Application
import Noel.Program.Atomic

/-! Client notation in ordinary Lean declarations. WP, TWP and Hoare triples
share postcondition syntax. Atomic triples bind the abstract states separately. -/
namespace Noel.Carol
/- The empty assertion is also useful in ordinary Lean terms, outside a
judgment or triple. Expose the operation itself in the client namespace. -/
export Jingle.Connectives (emp)
end Noel.Carol

namespace Noel.Carol.Local
open Jingle.BI Jingle.Std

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
meta def isAssertionType (ty? : Option Lean.Expr) : MetaM Bool := do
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

/-- Hoare triples are reusable. Write a wand into WP or TWP for a one-shot
contract that can capture spatial resources. -/
abbrev triple (p : Assertion) (E : CoPset) (e : Expr) (q : Val → Assertion) : Assertion :=
  iprop(□ (p -∗ safety E e q))

abbrev totalTriple (p : Assertion) (E : CoPset) (e : Expr) (q : Val → Assertion) : Assertion :=
  iprop(□ (p -∗ total E e q))

/- Keep the head symbol in the persistent context. The default box instance
would replace an introduced triple by its underlying wand. -/
open Jingle.ProofMode in
scoped instance (priority := high) keepTriple (P : Assertion) (E : CoPset)
    (e : Expr) (Q : Val → Assertion) :
    IntoPersistently false (triple P E e Q) (triple P E e Q) :=
  ⟨Jingle.BI.persistent (P := triple P E e Q)⟩

open Jingle.ProofMode in
scoped instance (priority := high) keepTotalTriple (P : Assertion) (E : CoPset)
    (e : Expr) (Q : Val → Assertion) :
    IntoPersistently false (totalTriple P E e Q) (totalTriple P E e Q) :=
  ⟨Jingle.BI.persistent (P := totalTriple P E e Q)⟩

/- With a fixed world the assertion carrier reduces to A before instance
lookup. Index the same rules on this form as well. -/
section
open Jingle.ProofMode
variable {L : Language} {A : Type} [AssertionLogic A]
variable {w : World L A} (σ : Canon.Hypotheses w) (P : A) (E : CoPset)
    (e : L.Expr) (Q : L.Val → A)

scoped instance (priority := high) keepWorldTriple :
    IntoPersistently false (@triple (ofWorld w σ) P E e Q) (@triple (ofWorld w σ) P E e Q) :=
  @keepTriple (ofWorld w σ) P E e Q

scoped instance (priority := high) keepWorldTotalTriple :
    IntoPersistently false (@totalTriple (ofWorld w σ) P E e Q) (@totalTriple (ofWorld w σ) P E e Q) :=
  @keepTotalTriple (ofWorld w σ) P E e Q
end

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

open Lean in
scoped elab "noel_logic%" : term => do
  match ← resolveLogic with
  | .ok c => return c
  | .error msg => throwError msg

scoped macro_rules
  | `(WP $e $[@ $m]? $q:noelPost) => do specArgs (← `(@safety noel_logic%)) e m q
  | `(TWP $e $[@ $m]? $q:noelPost) => do specArgs (← `(@total noel_logic%)) e m q
  | `({ $p } $e $[@ $m]? $q:noelPost) => do specArgs (← `(@triple noel_logic% iprop($p))) e m q
  | `(TOTAL { $p } $e $[@ $m]? $q:noelPost) => do specArgs (← `(@totalTriple noel_logic% iprop($p))) e m q

/- Atomic triples refer to the completed WP of the selected world. The
one-mask form reserves E for the implementation. An explicit pair describes
the client's opening E → F and runs the program at E. -/
abbrev atomicTriple {X Y : Type} (e : Expr) (E : CoPset) (inner : Option CoPset)
    (pre : X → Assertion) (post : X → Y → Assertion) (ret : X → Y → Val) : Assertion :=
  match inner with
  | none => Atomic.Triple.single c.world E e pre post ret
  | some F => Atomic.Triple c.world E F e pre post ret

declare_syntax_cat noelAtomicPost
syntax "⟨ " ident " => " term " | " term " ⟩" : noelAtomicPost
syntax "⟨ " term " | " term " ⟩" : noelAtomicPost
scoped syntax:90 "ATOMIC " "⟨ " ident " => " term " ⟩ " term:max
    " @ " term:max (", " term:max)? ppSpace noelAtomicPost : term

open Lean in
scoped macro_rules
  | `(ATOMIC ⟨ $x:ident => $P ⟩ $e @ $E $[, $F]? $post:noelAtomicPost) => do
    let inner ← match F with
      | none => `(none)
      | some f => `(some $f)
    match post with
    | `(noelAtomicPost| ⟨ $y:ident => $B | $r ⟩) =>
      `(@atomicTriple noel_logic% _ _ program($e) $E $inner
        (fun $x => iprop($P)) (fun $x $y => iprop($B)) (fun $x $y => $r))
    | `(noelAtomicPost| ⟨ $B | $r ⟩) =>
      `(@atomicTriple noel_logic% _ Unit program($e) $E $inner
        (fun $x => iprop($P)) (fun $x _ => iprop($B)) (fun $x _ => $r))
    | _ => Macro.throwUnsupported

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

namespace Noel.Carol
/- In an assertion slot the outer quotation is implicit. Bare True and
False are Lean propositions, so keep their embedding visible. -/
open Lean PrettyPrinter.Delaborator in
meta def assertionSyntax (a : Term) : Delab := do
  match a with
  | `(iprop(True)) => `(⌜$(mkIdent `True)⌝)
  | `(iprop(False)) => `(⌜$(mkIdent `False)⌝)
  | _ => Jingle.BI.unpackIprop a

end Noel.Carol
