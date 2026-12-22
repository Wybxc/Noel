import Noel.Canon.Hypotheses
import Noel.Carol.Bridge

/-! A local interpretation of client syntax. Only a library binder or
a recursive proof changes the family of assumptions for the current world. -/
namespace Noel.Carol.Local

/-- One lexical choice for the world, the assertions and all nested calls. -/
class Logic where
  lang : Language
  carrier : Type
  [bi : Noel.BI carrier]
  [persist : Persistence carrier]
  [updates : MaskedUpdate carrier]
  world : World lang carrier
  hypotheses : Canon.Hypotheses world := .closed

attribute [reducible] Logic.lang Logic.carrier Logic.world Logic.hypotheses
attribute [instance_reducible] Logic.bi Logic.persist Logic.updates
attribute [scoped instance] Logic.bi Logic.persist Logic.updates

abbrev ofWorld {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
    (w : World L A) (σ : Canon.Hypotheses w := .closed) : Logic :=
  { lang := L, carrier := A, world := w, hypotheses := σ }

variable [c : Logic]
abbrev Assertion := c.carrier
abbrev Val := c.lang.Val
abbrev Expr := c.lang.Expr
abbrev seq [c.lang.HasSeq] (e : Expr) (k : Val → Expr) : Expr :=
  Language.HasSeq.seq (L := c.lang) e k

/-- Ordinary calls instantiate a uniform theorem with no pending claims.
A library binder installs a local instance, which always takes priority. -/
scoped instance (priority := low) closed {L : Language} {A : Type} (w : World L A) :
    Canon.Hypotheses w := .closed

end Noel.Carol.Local

namespace Noel.Carol

/-- In a concrete language the surrounding Logic already fixes the world. -/
abbrev currentWorld [c : Local.Logic] := c.world

end Noel.Carol
