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

/-- Entries with the same query contribute distinct alternative preconditions. -/
def seed (d : I → Entry L A) : Family L A :=
  Fiber.existsAlong (fun i => (d i).query) (fun i => (d i).pre)

/-- A single context with a linear continuation. -/
def bindLayer (Y : Family L A) : Family L A :=
  Fiber.existsF (B := L.Expr → L.Expr) (Fiber.existsF (B := L.Expr)
    (Fiber.existsF (B := L.Val → A) fun ⟨⟨⟨q,K⟩,e⟩,P⟩ =>
      Connectives.pure (L.IsCtx K ∧ q.expr = K e) ∧ₙ Y ⟨q.mask, e, P⟩ ∗ₙ
        all fun v => P v -∗ₙ Y ⟨q.mask, K (L.ofVal v), q.post⟩))

def layer (S Y : Family L A) (q : Query L A) : A :=
  S q ∨ₙ wp w q.mask q.expr q.post ∨ₙ (Fiber.masked A).run Query.mask Query.mask Y q ∨ₙ
    bindLayer Y q ∨ₙ stepWP w Y q

/-- The least closure only supports proof construction inside the SCC. -/
def sat (S : Family L A) : Family L A := FP.least (layer w S)

end Noel.Canon
