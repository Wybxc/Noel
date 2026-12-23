import Noel.Program.WP

/-! Mutual recursion under a real step. The seed collects every input of
every group member, including logical inputs. The closure belongs to the
proof of the group and never changes the definition of wp. -/
namespace Noel.Canon
open Jingle.Std Connectives
open scoped Noel.Logic

section Closure
abbrev Operator (I A : Type) := (I → A) → I → A

variable {I A : Type} [BI A]

def eitherRule (K H : Operator I A) : Operator I A :=
  fun X q => K X q ∨ₙ H X q

def saturated (K : Operator I A) (S : I → A) :=
  FP.least (fun X q => S q ∨ₙ K X q)

variable {K : Operator I A}

private theorem close (m : FP.Mono K) (S : I → A) :
    FP.Below (fun q => S q ∨ₙ K (saturated K S) q) (saturated K S) :=
  FP.rollLeast (F := fun X q => S q ∨ₙ K X q)
    (fun _ _ h j => BI.or_elim BI.or_intro_l (BI.or_intro_right_trans (m h j)))

theorem seed_le (m : FP.Mono K) (S : I → A) : FP.Below S (saturated K S) :=
  fun q => Complete.trans BI.or_intro_l (close m S q)

theorem rules_le (m : FP.Mono K) (S : I → A) :
    FP.Below (K (saturated K S)) (saturated K S) :=
  fun q => Complete.trans BI.or_intro_r (close m S q)

end Closure

structure Entry (L : Language) (A : Type) where
  query : Query L A
  pre : A

variable {L : Language} {A I : Type} [BI A] [MaskedUpdate A]
variable (w : World L A)

/-- Entries with the same query contribute distinct alternative preconditions. -/
def seed (d : I → Entry L A) : Family L A :=
  Fiber.existsAlong (fun i => (d i).query) (fun i => (d i).pre)

/-- A single context with a linear continuation. -/
def bindLayer (Y : Family L A) (q : Query L A) : A :=
  someOf fun K : L.Expr → L.Expr => someOf fun e => someOf fun P : L.Val → A =>
    Connectives.pure (L.IsCtx K ∧ q.expr = K e) ∧ₙ Y ⟨q.mask, e, P⟩ ∗ₙ
      all fun v => P v -∗ₙ Y ⟨q.mask, K (L.ofVal v), q.post⟩

abbrev knownRule : Operator (Query L A) A :=
  fun _ q => wp w q.mask q.expr q.post
abbrev maskRule (L : Language) (A : Type) [BI A] [MaskedUpdate A] :
    Operator (Query L A) A :=
  fun Y q => MaskedUpdate.shift q.mask q.mask (Y q)

/-- The rule set used both to form and to justify the local closure. -/
def rules : Operator (Query L A) A :=
  eitherRule (knownRule w) (eitherRule (maskRule L A) (eitherRule bindLayer (stepWP w)))

/-- The least family containing all assumptions and closed under the rules. -/
def sat (S : Family L A) : Family L A := saturated (rules w) S

end Noel.Canon
