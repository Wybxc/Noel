import Noel.Carol.Context

/-! Applications in program positions. An ordinary Lean application wins.
The extra cases use the selected language's call and sequencing operations. -/
namespace Noel.Carol.Local

/-- A language may interpret values as call targets. No coercion from values
to Lean functions is installed. -/
class Calls (L : Language) where
  call : L.Val → L.Val → L.Expr

variable [c : Logic]

abbrev invoke [Calls c.lang] (f x : Val) : Expr :=
  Calls.call (L := c.lang) f x

abbrev chain [c.lang.HasSeq] (f : Val → Expr) (arg : Expr) : Expr :=
  seq arg f

/-- Preserve the application spelling when an enclosing frame survives. -/
instance (priority := high) chainFrame [c.lang.HasSeq] {f : Val → Expr} {arg : Expr} :
    Language.EvalFrame c.lang (chain f arg) arg (chain f) f :=
  Language.EvalFrame.seq (L := c.lang)

section
open Lean Elab Term

scoped syntax:max "program(" term ")" : term

private partial def unparen (e : Term) : Term :=
  match e with
  | `(($inner)) => unparen inner
  | _ => e

private meta def attempt (t : Term) (ty : Option Lean.Expr) : TermElabM Lean.Expr :=
  withoutErrToSorry <| withoutPostponing <| withSynthesize <| elabTermEnsuringType t ty

scoped elab_rules : term <= ty
  | `(program($e)) => do
    let `($f:term $x:term) := unparen e | return ← elabTerm e ty
    (attempt e ty) <|>
      (do attempt (← `(@invoke inferInstance inferInstance $f $x)) ty) <|>
      (do attempt (← `(@chain inferInstance inferInstance $f program($x))) ty) <|>
      (do attempt (← `(@chain inferInstance inferInstance
        (@invoke inferInstance inferInstance $f) program($x))) ty) <|>
      (elabTerm e ty)
end

end Noel.Carol.Local
