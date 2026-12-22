import Noel.Carol.Display

/-! Public notation entry point. Open Noel.Carol.Local for client syntax.
The explicit forms below remain available for semantic comparisons and
older clients. In these forms a bare double-braced post takes a function. -/
namespace Noel.Carol
open Lean Iris Iris.BI Iris.Std

/- Elaborate the world first, so the binder in a postcondition has the
machine's value type even before overloaded numerals are processed. -/
open Lean.Elab.Term Lean.Meta in
elab "noel_wp% " w:term:max : term => do
  let arg ← elabTerm w none
  let ty ← whnf (← inferType arg)
  if ty.isAppOf ``Canon.Stage then
    mkAppM ``Canon.Stage.run #[arg]
  else
    mkAppM ``Noel.wp #[arg]

syntax:max "WP[" term "]" ppSpace term:max ppSpace "{{ " ident ", " term " }}" : term
syntax:max "WP[" term "]" ppSpace term:max ppSpace "{{ " term " }}" : term
syntax:max "WP[" term "," term "]" ppSpace term:max ppSpace "{{ " ident ", " term " }}" : term
syntax:max "WP[" term "," term "]" ppSpace term:max ppSpace "{{ " term " }}" : term

macro_rules
  | `(WP[$w] $e {{ $v:ident, $q }}) => `((noel_wp% $w) ⊤ $e (fun $v => iprop($q)))
  | `(WP[$w] $e {{ $q }}) => `((noel_wp% $w) ⊤ $e $q)
  | `(WP[$w, $m] $e {{ $v:ident, $q }}) => `((noel_wp% $w) $m $e (fun $v => iprop($q)))
  | `(WP[$w, $m] $e {{ $q }}) => `((noel_wp% $w) $m $e $q)

syntax:max "TWP[" term "]" ppSpace term:max ppSpace "{{ " ident ", " term " }}" : term
syntax:max "TWP[" term "]" ppSpace term:max ppSpace "{{ " term " }}" : term
syntax:max "TWP[" term "," term "]" ppSpace term:max ppSpace "{{ " ident ", " term " }}" : term
syntax:max "TWP[" term "," term "]" ppSpace term:max ppSpace "{{ " term " }}" : term
macro_rules
  | `(TWP[$w] $e {{ $v:ident, $q }}) => `(twp $w ⊤ $e (fun $v => iprop($q)))
  | `(TWP[$w] $e {{ $q }}) => `(twp $w ⊤ $e $q)
  | `(TWP[$w, $m] $e {{ $v:ident, $q }}) => `(twp $w $m $e (fun $v => iprop($q)))
  | `(TWP[$w, $m] $e {{ $q }}) => `(twp $w $m $e $q)

syntax:max "SPEC[" term "]" "{" term "}" term:max "{{" ident "," term "}}" : term
syntax:max "SPEC[" term "," term "]" "{" term "}" term:max "{{" ident "," term "}}" : term
macro_rules
  | `(SPEC[$w] { $p } $e {{ $v:ident, $q }}) =>
    `(iprop($p -∗ WP[$w] $e {{ $v, $q }}))
  | `(SPEC[$w, $m] { $p } $e {{ $v:ident, $q }}) =>
    `(iprop($p -∗ WP[$w, $m] $e {{ $v, $q }}))

macro:max "WP[" w:term "]" e:term:max "{{" "_" "," q:term "}}" : term =>
  `(WP[$w] $e {{ _result, $q }})
macro:max "WP[" w:term "," m:term "]" e:term:max "{{" "_" "," q:term "}}" : term =>
  `(WP[$w, $m] $e {{ _result, $q }})
macro:max "TWP[" w:term "]" e:term:max "{{" "_" "," q:term "}}" : term =>
  `(TWP[$w] $e {{ _result, $q }})
macro:max "TWP[" w:term "," m:term "]" e:term:max "{{" "_" "," q:term "}}" : term =>
  `(TWP[$w, $m] $e {{ _result, $q }})
macro:max "SPEC[" w:term "]" "{" p:term "}" e:term:max "{{" "_" "," q:term "}}" : term =>
  `(SPEC[$w] { $p } $e {{ _result, $q }})
macro:max "SPEC[" w:term "," m:term "]" "{" p:term "}" e:term:max "{{" "_" "," q:term "}}" : term =>
  `(SPEC[$w, $m] { $p } $e {{ _result, $q }})

@[app_unexpander wp, app_unexpander Canon.Stage.run]
meta def unexpandWP : PrettyPrinter.Unexpander
  | `($_ $w $m $e $q) => do
    match m, q with
    | `(⊤), `(fun $v:ident => $b) => `(WP[$w] $e {{ $v, $b }})
    | `(⊤), _ => `(WP[$w] $e {{ $q }})
    | _, `(fun $v:ident => $b) => `(WP[$w, $m] $e {{ $v, $b }})
    | _, _ => `(WP[$w, $m] $e {{ $q }})
  | _ => throw ()

@[app_unexpander twp]
meta def unexpandTWP : PrettyPrinter.Unexpander
  | `($_ $w $m $e $q) => do
    match m, q with
    | `(⊤), `(fun $v:ident => $b) => `(TWP[$w] $e {{ $v, $b }})
    | `(⊤), _ => `(TWP[$w] $e {{ $q }})
    | _, `(fun $v:ident => $b) => `(TWP[$w, $m] $e {{ $v, $b }})
    | _, _ => `(TWP[$w, $m] $e {{ $q }})
  | _ => throw ()

end Noel.Carol
