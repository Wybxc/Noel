import Noel.Carol.Local

/-! Recover client notation both on the original abbreviations and after
a rule has produced a semantic WP. Leave foreign judgments explicit. -/
namespace Noel.Carol.Local
open Lean Meta PrettyPrinter.Delaborator SubExpr

/- Proof state printing may run without the usual instance cache. -/
private meta def current : DelabM Lean.Expr := do
  let ctx ← getLCtx
  let locals := ctx.getFVarIds.toList.filterMap fun i =>
    let decl := ctx.get! i
    if decl.binderInfo.isInstImplicit || decl.isLet then some decl else none
  let some inst ← withLCtx ctx #[] <| withLocalInstances locals
      (synthInstance? (mkConst ``Logic)) | failure
  return inst

private meta def same (x y : Lean.Expr) : DelabM Unit := do
  guard (← withNewMCtxDepth <| withReducible <| isDefEq x y)

private meta def printPost : DelabM (TSyntax `noelPost) := do
  let fn ← getExpr
  if !fn.isLambda then
    let v := mkIdent ((← getLCtx).getUnusedName `v)
    let q ← delab
    return ← `(noelPost| { $v => $q $v })
  let `(fun $v:ident => $q) ← delab | failure
  let q ← Iris.BI.unpackIprop q
  if fn.bindingBody!.hasLooseBVar 0 then
    `(noelPost| { $v => $q })
  else
    `(noelPost| { $q })

private meta def printBody (isTriple isTotal : Bool) : Delab := do
  let xs := (← getExpr).getAppArgs
  let E := xs.size - 3
  let m ← if xs[E]!.isAppOf ``Iris.Std.Top.top then pure none
    else some <$> withNaryArg E delab
  let e ← withNaryArg (E+1) delab
  let q ← withAppArg printPost
  if isTriple then
    let p ← Iris.BI.unpackIprop (← withNaryArg 1 delab)
    if isTotal then `(TOTAL { $p } $e $[@ $m]? $q:noelPost)
    else `({ $p } $e $[@ $m]? $q:noelPost)
  else
    if isTotal then `(TWP $e $[@ $m]? $q:noelPost)
    else `(WP $e $[@ $m]? $q:noelPost)

@[scoped delab app.Noel.Carol.Local.triple, scoped delab app.Noel.Carol.Local.totalTriple,
  scoped delab app.Noel.Carol.Local.safety, scoped delab app.Noel.Carol.Local.total,
  scoped delab app.Noel.Canon.Stage.run, scoped delab app.Noel.wp, scoped delab app.Noel.twp]
meta def printSpec : Delab := do
  let t ← getExpr
  let xs := t.getAppArgs
  guard !(← getPPOption pp.explicit.get)
  let isTriple := t.isAppOf ``triple || t.isAppOf ``totalTriple
  let isTotal := t.isAppOf ``total || t.isAppOf ``totalTriple || t.isAppOf ``twp
  if t.isAppOf ``Canon.Stage.run then
    let c ← current
    guard (xs.size == 9)
    same xs[2]! (mkApp (mkConst ``Logic.world) c)
    same xs[5]! (mkApp (mkConst ``Logic.stage) c)
  else if t.isAppOf ``wp || t.isAppOf ``twp then
    let c ← current
    guard (xs.size == 8)
    same xs[4]! (mkApp (mkConst ``Logic.world) c)
    unless isTotal do
      let stage := mkApp (mkConst ``Logic.stage) c
      guard ((← withReducible <| whnf stage).isAppOf ``Canon.Stage.closed)
  else
    guard (xs.size == if isTriple then 5 else 4)
    let active ← (do same xs[0]! (← current); pure true) <|> pure false
    unless active do
      -- A foreign abbreviation also has a hidden instance. Reconstruct the
      -- lexical binding once for the entire triple, including nested calls.
      let inst ← withNaryArg 0 do
        if (← getExpr).isAppOfArity ``inferInstance 2 then withAppArg delab else delab
      let body ← withLetDecl `this (mkConst ``Logic) xs[0]! fun _ => printBody isTriple isTotal
      return ← `(letI := $inst; $body)
  printBody isTriple isTotal

end Noel.Carol.Local
