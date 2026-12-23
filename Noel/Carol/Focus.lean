import Noel.Carol.Display

/-! Search the evaluation path certified by the language. No traversal of
arbitrary Lean subterms is involved. Only the selected rule changes the goal. -/
namespace Noel.Carol
open Lean Meta Elab Tactic

/-- Find the program at the head of a logical judgment. The last three
arguments are the mask, the program and the postcondition in every mode. -/
private partial def program? (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let t := (← instantiateMVars t).consumeMData.headBeta
  let args := t.getAppArgs
  if t.isAppOfArity ``Local.safety 4 || t.isAppOfArity ``Local.total 4 then
    return some (mkApp (mkConst ``Local.Logic.lang) args[0]!, args[2]!)
  if t.isAppOfArity ``Noel.wp 8 || t.isAppOfArity ``Noel.twp 8 ||
      t.isAppOfArity ``Canon.Hypotheses.judges 9 then
    return some (args[0]!, args[args.size - 2]!)
  let some t' ← withReducible <| unfoldDefinition? t | return none
  withIncRecDepth <| program? t'

/-- One dictionary per hole. The outer frames are composed into the proof
passed to the cut, so a successful call leaves a flat residual program. -/
private partial def frames (L e : Expr) (path : Array Expr := #[])
    (seen : Array Expr := #[]) : MetaM (Array Expr) := withIncRecDepth do
  if e.hasExprMVar || seen.contains e then return path
  let cls := mkApp2 (mkConst ``Language.EvalFrame) L e
  let (args, _, _) ← forallMetaTelescope (← inferType cls)
  let goal := mkAppN cls args
  let some frame ← synthInstance? goal | return path
  let part ← instantiateMVars goal.getAppArgs[2]!
  if part.hasExprMVar || (← withReducible <| isDefEq e part) then return path
  let frame ← instantiateMVars frame
  let composed ← match path.back? with
    | none => pure frame
    | some outer => mkAppM ``Language.EvalFrame.descend #[outer, frame]
  frames L part (path.push composed) (seen.push e)

/- Each alternative includes the entire precondition proof. On failure,
Lean restores both unification variables and the spatial context. -/
elab "carol_focus " useSpec:tactic : tactic => withMainContext do
  let some goal := Jingle.ProofMode.parseProofGoal? (← getMainTarget)
    | throwError "expected a proof-mode goal"
  let some (L, e) ← program? goal.goal | throwError "expected a WP or TWP goal"
  let path ← frames L e
  if path.isEmpty then throwError "no certified inner evaluation position"
  let alts ← path.reverse.mapM fun frame => do
    let pf ← Term.exprToSyntax frame
    `(tactic| (first | (iapply (wp_focus _ $pf); $useSpec)
                     | (iapply (Canon.Hypotheses.focus _ $pf); $useSpec)
                     | (iapply (twp_focus _ $pf); $useSpec)))
  evalTactic (← `(tactic| first $[| $alts:tactic]*))

end Noel.Carol
