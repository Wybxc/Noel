import Noel.Canon.Hypotheses
import Noel.Carol.Bridge

/-! Two views of one program environment. Generic clients take a packed
logic. A language with a known world only needs its local assumptions. -/
namespace Noel.Carol

/-- Select a program environment explicitly. Raw Canon hypotheses remain
ordinary data. Semi-output indices let Lean recover the packed view, while
a concrete request still has to match its specified world. -/
class LogicFor {L : semiOutParam Language} {A : semiOutParam Type}
    (w : semiOutParam (World L A)) where
  hypotheses : Canon.Hypotheses w

attribute [reducible] LogicFor.hypotheses

abbrev LogicFor.closed {L : Language} {A : Type} {w : World L A} : LogicFor w :=
  ⟨.closed⟩

namespace Local

/-- One lexical choice for the world, the assertions and all nested calls. -/
class Logic where
  lang : Language
  carrier : Type
  [bi : Noel.BI carrier]
  [persist : Persistence carrier]
  [updates : MaskedUpdate carrier]
  world : World lang carrier
  context : LogicFor world

abbrev Logic.hypotheses (c : Logic) := c.context.hypotheses

attribute [reducible] Logic.lang Logic.carrier Logic.world Logic.context
attribute [instance_reducible] Logic.bi Logic.persist Logic.updates
attribute [scoped instance] Logic.bi Logic.persist Logic.updates

abbrev ofWorld {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
    (w : World L A) (σ : Canon.Hypotheses w) : Logic :=
  { lang := L, carrier := A, world := w, context := ⟨σ⟩ }

/-- Recover the packed view from the chosen world. The hypotheses determine
the language and carrier before the resource instances are resolved. -/
scoped instance ambient {L : Language} {A : Type} {w : World L A}
    [h : LogicFor w] [Noel.BI A] [Persistence A] [MaskedUpdate A] : Logic :=
  ofWorld w h.hypotheses

variable [c : Logic]
abbrev Assertion := c.carrier
abbrev Val := c.lang.Val
abbrev Expr := c.lang.Expr
abbrev seq [c.lang.HasSeq] (e : Expr) (k : Val → Expr) : Expr :=
  Language.HasSeq.seq (L := c.lang) e k

/-- A generic client can call a library specialized to its world. -/
scoped instance active : LogicFor c.world := c.context

end Local
end Noel.Carol
