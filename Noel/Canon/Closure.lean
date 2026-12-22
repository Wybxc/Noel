import Noel.Program.WP

/-! Mutual recursion under a real step. The seed collects every input of
every group member, including logical inputs. The closure belongs to the
proof of the group and never changes the definition of wp. -/
namespace Noel.Canon
open Iris.Std Connectives
open scoped Noel.Logic

structure Entry (L : Language) (A : Type) where
  query : Query L A
  pre : A

variable {L : Language} {A I : Type} [BI A] [MaskedUpdate A]
variable (w : World L A)

def seed (d : I → Entry L A) (q : Query L A) : A :=
  OrderOps.join fun P => ∃ i, (d i).query = q ∧ (d i).pre = P

/-- A single context with a linear continuation. -/
def bindLayer (Y : Family L A) (q : Query L A) : A :=
  someOf fun K : L.Expr → L.Expr => someOf fun e : L.Expr => someOf fun P : L.Val → A =>
    Connectives.pure (L.IsCtx K ∧ q.expr = K e) ∧ₙ Y ⟨q.mask, e, P⟩ ∗ₙ
      all fun v => P v -∗ₙ Y ⟨q.mask, K (L.ofVal v), q.post⟩

def layer (S Y : Family L A) (q : Query L A) : A :=
  S q ∨ₙ wp w q.mask q.expr q.post ∨ₙ MaskedUpdate.shift q.mask q.mask (Y q) ∨ₙ
    bindLayer Y q ∨ₙ stepWP w Y q

/-- The least closure only supports proof construction inside the SCC. -/
def sat (S : Family L A) : Family L A := FP.least (layer w S)

end Noel.Canon
