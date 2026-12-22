import Noel.Program.WP

/-! Mutual recursion under a real step. The seed collects every input of
every group member, including logical inputs. The closure belongs to the
proof of the group and never changes the definition of wp. -/
namespace Noel.Canon
open Iris Iris.BI Iris.Std

structure Entry (L : Language) (A : Type) where
  query : Query L A
  pre : A

variable {L : Language} {A I : Type} [BI A] [BIFUpdate A]
variable (w : World L A)

def seed (d : I → Entry L A) (q : Query L A) : A :=
  BIBase.sExists fun P => ∃ i, (d i).query = q ∧ (d i).pre = P

/-- A single context with a linear continuation. -/
def bindLayer (Y : Family L A) (q : Query L A) : A :=
  iprop(∃ (K : L.Expr → L.Expr) (e : L.Expr) (P : L.Val → A),
    ⌜L.IsCtx K ∧ q.expr = K e⌝ ∧ Y ⟨q.mask, e, P⟩ ∗
      ∀ v, P v -∗ Y ⟨q.mask, K (L.ofVal v), q.post⟩)

def layer (S Y : Family L A) (q : Query L A) : A :=
  iprop(S q ∨ wp w q.mask q.expr q.post ∨ (|={q.mask}=> Y q) ∨
    bindLayer Y q ∨ stepWP w Y q)

/-- The least closure only supports proof construction inside the SCC. -/
def sat (S : Family L A) : Family L A := FP.least (layer w S)

end Noel.Canon
