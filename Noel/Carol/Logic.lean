import Noel.Canon.Stage
import Noel.Carol.Bridge

/-! A local interpretation for client specifications. The semantic layers
continue to take their world and stage as ordinary arguments. -/
namespace Noel.Carol.Local

/-- The interpreter and its current proof stage travel together.
The closed stage is the ordinary world. Do not install a global default. -/
class Logic where
  lang : Language
  carrier : Type
  [bi : Noel.BI carrier]
  [persist : Persistence carrier]
  [updates : MaskedUpdate carrier]
  world : World lang carrier
  stage : Canon.Stage world := .closed

attribute [reducible] Logic.lang Logic.carrier Logic.world Logic.stage
attribute [instance_reducible] Logic.bi Logic.persist Logic.updates
attribute [scoped instance] Logic.bi Logic.persist Logic.updates

abbrev ofWorld {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
    (w : World L A) (σ : Canon.Stage w := .closed) : Logic :=
  { lang := L, carrier := A, world := w, stage := σ }

/-- Rebind the interpretation at a recursive provider boundary. -/
abbrev ofStage {L : Language} {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]
    {w : World L A} (σ : Canon.Stage w) : Logic :=
  ofWorld w σ

variable [c : Logic]
abbrev Assertion := c.carrier
abbrev Val := c.lang.Val
abbrev Expr := c.lang.Expr
abbrev seq [c.lang.HasSeq] (e : Expr) (k : Val → Expr) : Expr :=
  Language.HasSeq.seq (L := c.lang) e k

end Noel.Carol.Local

namespace Noel.Carol
open Canon

/-- The provider and its callback share an interpretation, selected once
by the enclosing declaration. There is no default Ambient instance. -/
class Ambient {L : Language} {A : Type} (w : World L A) where
  stage : Stage w

abbrev Ambient.context {L : Language} {A : Type} {w : World L A}
    [Noel.BI A] [Persistence A] [MaskedUpdate A] (c : Ambient w) : Local.Logic :=
  Local.ofStage c.stage

abbrev inWorld {L : Language} {A : Type} (w : World L A) : Ambient w := ⟨.closed⟩

/-- In a concrete language the surrounding Logic already fixes the world. -/
abbrev currentWorld [c : Local.Logic] := c.world

end Noel.Carol
