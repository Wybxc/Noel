import Noel.Carol.Notation

/-! Recover client notation both on the original abbreviations and after
a rule has produced a semantic WP. Leave foreign judgments explicit. -/
namespace Noel.Carol.Local
open Lean Meta PrettyPrinter.Delaborator SubExpr

/- Proof state printing may run without the usual instance cache. -/
private meta def fromContext (k : MetaM α) : DelabM α := do
  let ctx ← getLCtx
  let initial := (← read).lctxInitIndices
  -- Let Lean recognize instances, including ordinary class-typed binders
  -- and reducible aliases. Only a new telescope replaces the outer context.
  let locals := ctx.getFVarIds.toList.map (ctx.get! ·)
  withLCtx ctx #[] <| withLocalInstances locals do
    let is ← getLocalInstances
    let decl := fun (i : LocalInstance) => ctx.get! i.fvar.fvarId!
    if is.any (fun i => programInstance i && initial ≤ (decl i).index && !(decl i).isLet) then
      withLCtx ctx (is.filter (fun i => initial ≤ (decl i).index || !programInstance i)) k
    else k

private meta def current : DelabM Lean.Expr := do
  let .ok inst ← fromContext resolveLogic | failure
  return inst

/- In a comparison, Lean's default class printer can erase the selected
world on both sides. Keep the explicit dictionary in the displayed term. -/
@[scoped delab app.Noel.Carol.Local.ambient, scoped delab app.Noel.Carol.LogicFor.hypotheses]
meta def printSelection : Delab := do
  guard !(← getPPOption pp.explicit.get)
  let t ← getExpr
  guard ((t.isAppOfArity ``ambient 5 || t.isAppOfArity ``LogicFor.hypotheses 4) &&
    t.getAppArgs[3]!.isFVar)
  let h ← withNaryArg 3 delab
  if t.isAppOf ``ambient then `($(mkIdent `Local.ambient) ($(mkIdent `h) := $h))
  else `($h.$(mkIdent `hypotheses))

private meta def same (x y : Lean.Expr) : DelabM Unit := do
  guard (← withNewMCtxDepth <| withReducibleAndInstances <| isDefEq x y)

/- The raw order notation also covers foreign orders on a shared carrier.
Use the client judgment only when its inferred instance agrees. -/
@[scoped delab app.Jingle.OrderOps.entails]
meta def printEntailment : Delab := whenPPOption getPPNotation do
  guard !(← getPPOption pp.explicit.get)
  let e ← getExpr
  guard (e.isAppOfArity ``Jingle.OrderOps.entails 4)
  let args := e.getAppArgs
  let some bi ← fromContext <| synthInstance? (mkApp (mkConst ``Noel.BI) args[0]!) | failure
  let shared ← mkAppOptM ``Noel.BI.toBI #[none, some bi]
  let relation ← mkAppOptM ``Jingle.BI.toEntailment #[none, some shared]
  let order ← mkAppOptM ``Jingle.Entailment.toOrderOps #[none, some relation]
  same args[1]! order
  let p ← Jingle.BI.unpackIprop (← withNaryArg 2 delab)
  let q ← Jingle.BI.unpackIprop (← withNaryArg 3 delab)
  `($p ⊢ $q)

/- Try the indexed form the client wrote. A packed local instance can
take precedence, so verify the short binding in its actual scope. -/
private meta def underSelection (i : Nat) (body : Delab) : Delab := do
  let env := (← getExpr).getAppArgs[i]!
  let bind (inst : Lean.Expr) (name : Delab) (check : Bool) : Delab := do
    let choice ← name
    withLetDecl `this (← inferType inst) inst fun _ => do
      if check then same env (← current)
      `(letI := $choice; $(← body))
  (do guard (env.isAppOfArity ``ambient 5)
      let h := env.getAppArgs[3]!
      guard h.isFVar
      bind h (withNaryArg i <| withNaryArg 3 delab) true) <|>
    bind env (withNaryArg i do
      if env.isAppOfArity ``inferInstance 2 then return ← withAppArg delab
      -- A record literal or LogicFor.closed needs its index to read back.
      let annotate := !env.isFVar &&
        (env.isAppOf ``Logic.mk || (← whnfR (← inferType env)).isAppOf ``LogicFor)
      withTypeAscription delab annotate) false

/- A named assertion can hide the program environment just like a WP.
Only omit an instance when elaboration would recover the same one. -/
@[scoped delab app]
meta def printNamed : Delab := whenPPOption getPPNotation do
  guard !(← getPPOption getPPExplicit)
  let e ← getExpr
  guard e.isApp
  let args := e.getAppArgs
  let params ← getParamKinds e.getAppFn args
  let mut selected := none
  let mut count := 0
  for arg in args, param in params, i in [:args.size] do
    unless param.bInfo.isInstImplicit do continue
    let ty ← whnfR (← inferType arg)
    unless programEnv ty do continue
    count := count + 1
    let canHide ← fromContext do
      let some value ← synthInstance? ty | return false
      unless ← uniqueSelection ty value do return false
      withNewMCtxDepth <| withReducibleAndInstances <| isDefEq value arg
    unless canHide do selected := some i
  let some i := selected | failure
  let t ← inferType e
  guard (t.isProp || (← fromContext (isAssertionType t)))
  if count > 1 then return ← withOptionAtCurrPos `pp.explicit true delabApp
  underSelection i delabApp

private meta def printPost : DelabM (TSyntax `noelPost) := do
  let fn ← getExpr
  if !fn.isLambda then
    let v := mkIdent ((← getLCtx).getUnusedName `v)
    let q ← delab
    return ← `(noelPost| { $v => $q $v })
  let `(fun $v:ident => $q) ← delab | failure
  let q ← Jingle.BI.unpackIprop q
  if fn.bindingBody!.hasLooseBVar 0 then
    `(noelPost| { $v => $q })
  else
    `(noelPost| { $q })

/- A language rule may expose its raw call constructor in a continuation.
Only abbreviate it if the active language interprets this very operation
as a value call. Leave similar constructors in other languages alone. -/
private meta def isConcreteCall (t : Lean.Expr) : DelabM Bool := do
  unless t.isApp && t.appFn!.isApp && t.getAppFn.isConst do return false
  let lang := mkApp (mkConst ``Logic.lang) (← current)
  let some calls ← synthInstance? (mkApp (mkConst ``Calls) lang) | return false
  withNewMCtxDepth <| withReducibleAndInstances <|
    isDefEq t.appFn!.appFn! (mkApp2 (mkConst ``Calls.call) lang calls)

/- Applications are reconstructed only inside the program slot. This keeps
host-level Lean applications and numeric values untouched elsewhere. -/
private partial def printProgram : Delab := do
  let t ← getExpr
  if t.isAppOfArity ``chain 4 || t.isAppOfArity ``invoke 4 then
    let f ← withNaryArg 2 printProgram
    let x ← withNaryArg 3 printProgram
    return ← `($f $x)
  if t.isAppOfArity ``Language.HasSeq.seq 4 && t.appArg!.isAppOfArity ``invoke 3 then
    let f ← withNaryArg 3 printProgram
    let x ← withNaryArg 2 printProgram
    return ← `($f $x)
  if t.isAppOfArity ``invoke 3 then
    return ← withNaryArg 2 delab
  if ← isConcreteCall t then
    let f ← withAppFn <| withAppArg delab
    let x ← withAppArg delab
    return ← `($f $x)
  delab

private meta def printBody (isTriple isTotal : Bool) : Delab := do
  let xs := (← getExpr).getAppArgs
  let E := xs.size - 3
  let m ← if xs[E]!.isAppOf ``Jingle.Std.Top.top then pure none
    else some <$> withNaryArg E delab
  let e ← withNaryArg (E+1) printProgram
  let q ← withAppArg printPost
  if isTriple then
    let p ← Jingle.BI.unpackIprop (← withNaryArg 1 delab)
    if isTotal then `(TOTAL { $p } $e $[@ $m]? $q:noelPost)
    else `({ $p } $e $[@ $m]? $q:noelPost)
  else
    if isTotal then `(TWP $e $[@ $m]? $q:noelPost)
    else `(WP $e $[@ $m]? $q:noelPost)

/- The pre-state binds across three separate lambdas. Use one fresh name
in all three positions, and omit only an unused unit post-state. -/
private meta def atomicBinder (fallback : Name) : DelabM Name := do
  let fn ← getExpr
  guard fn.isLambda
  let n := fn.bindingName!.eraseMacroScopes
  return (← getLCtx).getUnusedName (if n.isAnonymous || n.isInternal then fallback else n)

private meta def printAtomicBody : Delab := do
  let xs := (← getExpr).getAppArgs
  let e ← withNaryArg 3 printProgram
  let E ← withNaryArg 4 delab
  let F ← if xs[5]!.isAppOf ``Option.none then pure none else do
    guard (xs[5]!.isAppOf ``Option.some)
    some <$> withNaryArg 5 (withAppArg delab)
  let x ← withNaryArg 6 (atomicBinder `x)
  let pre ← assertionSyntax (← withNaryArg 6 (withBindingBody x delab))
  for i in [7, 8] do
    guard (xs[i]!.isLambda && xs[i]!.bindingBody!.isLambda)
  let y ← withNaryArg 7 (withBindingBody x (atomicBinder `y))
  let body := fun i => withNaryArg i (withBindingBody x (withBindingBody y delab))
  let post ← assertionSyntax (← body 7)
  let ret ← body 8
  let omitY := xs[2]!.isConstOf ``Unit && [7, 8].all fun i =>
    !(xs[i]!.bindingBody!.bindingBody!.hasLooseBVar 0)
  let rhs ← if omitY then `(noelAtomicPost| ⟨ $post | $ret ⟩)
    else `(noelAtomicPost| ⟨ $(mkIdent y) => $post | $ret ⟩)
  `(ATOMIC ⟨ $(mkIdent x) => $pre ⟩ $e @ $E $[, $F]? $rhs:noelAtomicPost)

@[scoped delab app.Noel.Carol.Local.atomicTriple]
meta def printAtomic : Delab := whenPPOption getPPNotation do
  let t ← getExpr
  guard (t.getAppNumArgs == 9 && !(← getPPOption pp.explicit.get))
  let active ← (do same t.getAppArgs[0]! (← current); pure true) <|> pure false
  if active then printAtomicBody else underSelection 0 printAtomicBody

@[scoped delab app.Noel.Carol.Local.triple, scoped delab app.Noel.Carol.Local.totalTriple,
  scoped delab app.Noel.Carol.Local.safety, scoped delab app.Noel.Carol.Local.total,
  scoped delab app.Noel.Canon.Hypotheses.judges, scoped delab app.Noel.wp, scoped delab app.Noel.twp]
meta def printSpec : Delab := do
  let t ← getExpr
  let xs := t.getAppArgs
  guard !(← getPPOption pp.explicit.get)
  let isTriple := t.isAppOf ``triple || t.isAppOf ``totalTriple
  let isTotal := t.isAppOf ``total || t.isAppOf ``totalTriple || t.isAppOf ``twp
  if t.isAppOf ``Canon.Hypotheses.judges then
    let c ← current
    guard (xs.size == 9)
    same xs[2]! (mkApp (mkConst ``Logic.world) c)
    same xs[5]! (mkApp (mkConst ``Logic.hypotheses) c)
  else if t.isAppOf ``wp || t.isAppOf ``twp then
    let c ← current
    guard (xs.size == 8)
    same xs[4]! (mkApp (mkConst ``Logic.world) c)
    unless isTotal do
      let assumptions := mkApp (mkConst ``Logic.hypotheses) c
      guard ((← withReducible <| whnf assumptions).isAppOf ``Canon.Hypotheses.closed)
  else
    guard (xs.size == if isTriple then 5 else 4)
    let active ← (do same xs[0]! (← current); pure true) <|> pure false
    unless active do return ← underSelection 0 (printBody isTriple isTotal)
  printBody isTriple isTotal

end Noel.Carol.Local

namespace Noel.Carol
open Lean Meta PrettyPrinter.Delaborator SubExpr

/-- Recreate the lexical environment while printing the entire law. Keep
foreign judgments explicit, even if the two worlds share a carrier. -/
@[scoped delab app.Noel.Carol.closedIn]
meta def printClosed : Delab := do
  guard !(← getPPOption pp.explicit.get)
  let e ← getExpr
  guard (e.getAppNumArgs == 5 && e.appArg!.isLambda)
  let w := e.getAppArgs[2]!
  let name := (← getLCtx).getUnusedName `hyp
  let body ← withAppArg <| withBindingBody' name pure fun σ => do
    let c ← try Local.fromContext (mkAppM ``Local.ofWorld #[w,σ])
      catch _ => failure
    withLetDecl `this (mkConst ``Local.Logic) c fun _ => delab
  guard (body.raw.find? fun t => t.isIdent && t.getId == name).isNone
  let world ← withNaryArg 2 delab
  `(closed $world => $(← assertionSyntax body))

end Noel.Carol
