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

/-- Calls inherit the ambient judgment for its own world. With no logic
in scope the caller must supply a library or a closed context. -/
scoped instance active : Canon.Hypotheses c.world := c.hypotheses

end Noel.Carol.Local
