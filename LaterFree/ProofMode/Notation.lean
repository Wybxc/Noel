import LaterFree.Program.WP
import Iris.ProofMode

/-! A world is explicit. SPEC is a linear wand. Add □ at the call site for reuse. -/
namespace LaterFree
open Iris Iris.BI Iris.Std

syntax:max "WP[" term "]" ppSpace term:max ppSpace "{{ " ident ", " term " }}" : term
syntax:max "WP[" term "]" ppSpace term:max ppSpace "{{ " term " }}" : term
syntax:max "WP[" term "," term "]" ppSpace term:max ppSpace "{{ " ident ", " term " }}" : term
syntax:max "WP[" term "," term "]" ppSpace term:max ppSpace "{{ " term " }}" : term

macro_rules
  | `(WP[$w] $e {{ $v:ident, $q }}) => `(wp $w ⊤ $e (fun $v => iprop($q)))
  | `(WP[$w] $e {{ $q }}) => `(wp $w ⊤ $e $q)
  | `(WP[$w, $m] $e {{ $v:ident, $q }}) => `(wp $w $m $e (fun $v => iprop($q)))
  | `(WP[$w, $m] $e {{ $q }}) => `(wp $w $m $e $q)

syntax:max "SPEC[" term "]" "{" term "}" term:max "{{" ident "," term "}}" : term
syntax:max "SPEC[" term "," term "]" "{" term "}" term:max "{{" ident "," term "}}" : term
macro_rules
  | `(SPEC[$w] { $p } $e {{ $v:ident, $q }}) =>
    `(iprop($p -∗ WP[$w] $e {{ $v, $q }}))
  | `(SPEC[$w, $m] { $p } $e {{ $v:ident, $q }}) =>
    `(iprop($p -∗ WP[$w, $m] $e {{ $v, $q }}))

open Lean in
@[app_unexpander wp]
meta def unexpandWP : PrettyPrinter.Unexpander
  | `($_ $w $m $e $q) => do
    match m, q with
    | `(⊤), `(fun $v:ident => $b) => `(WP[$w] $e {{ $v, $b }})
    | `(⊤), _ => `(WP[$w] $e {{ $q }})
    | _, `(fun $v:ident => $b) => `(WP[$w, $m] $e {{ $v, $b }})
    | _, _ => `(WP[$w, $m] $e {{ $q }})
  | _ => throw ()

end LaterFree
