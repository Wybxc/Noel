import Noel.Carol.Notation
import Noel.Program.Rules

namespace Noel.Carol
open Iris Iris.BI
open Lean

/-- Apply a contract at an explicit sequence or at the final call. Materialize
the selected proof-mode term once. This also consumes a linear specification.
Only the listed inputs and the specification enter the left premise. -/
macro "wp_apply " h:pmTerm " using " "[" rs:ident* "]" " as " v:ident hv:introPat : tactic => do
  let names := rs.toList.map (·.getId)
  unless names.eraseDups.length == names.length do
    Macro.throwError "wp_apply: each input can be selected only once"
  `(tactic| (
    ihave Hspec := $h:pmTerm
    first | iapply wp_seq_cut | iapply Canon.Stage.seqCut
          | iapply wp_wand | iapply Canon.Stage.wand
    isplitl [Hspec $rs*]
    · iapply Hspec
      iframe ∗ #
    iintro %$v $hv:introPat))

macro "wp_ret" : tactic => `(tactic| first | iapply wp_return | iapply Canon.Stage.ret)

end Noel.Carol
