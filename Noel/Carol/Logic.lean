import Noel.Canon.Hypotheses
import Noel.Carol.Bridge

/-! Two views of one program environment. Generic clients take a packed
logic. A language with a known world only needs its local assumptions. -/
namespace Noel.Carol

/-- A library can bind this instance once in a Lean section. There is no
default instance, including for a world whose state interpretation is known. -/
abbrev LogicFor {L : Language} {A : Type} (w : World L A) := Canon.Hypotheses w

namespace Local

/-- One lexical choice for the world, the assertions and all nested calls. -/
class Logic where
  lang : Language
  carrier : Type
  [bi : Noel.BI carrier]
  [persist : Persistence carrier]
  [updates : MaskedUpdate carrier]
  world : World lang carrier
  hypotheses : Canon.Hypotheses world

attribute [reducible] Logic.lang Logic.carrier Logic.world Logic.hypotheses
attribute [instance_reducible] Logic.bi Logic.persist Logic.updates
attribute [scoped instance] Logic.bi Logic.persist Logic.updates

abbrev ofWorld {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
    (w : World L A) (σ : Canon.Hypotheses w) : Logic :=
  { lang := L, carrier := A, world := w, hypotheses := σ }

/-- Recover the packed view from the chosen world. The hypotheses determine
the language and carrier before the resource instances are resolved. -/
scoped instance ambient {L : Language} {A : Type} {w : World L A}
    [h : LogicFor w] [Noel.BI A] [Persistence A] [MaskedUpdate A] : Logic :=
  ofWorld w h

variable [c : Logic]
abbrev Assertion := c.carrier
abbrev Val := c.lang.Val
abbrev Expr := c.lang.Expr
abbrev seq [c.lang.HasSeq] (e : Expr) (k : Val → Expr) : Expr :=
  Language.HasSeq.seq (L := c.lang) e k

/-- A generic client can call a library specialized to its world. -/
scoped instance active : LogicFor c.world := c.hypotheses

end Local
end Noel.Carol
