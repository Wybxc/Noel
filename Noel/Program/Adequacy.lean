import Noel.Vault.Update
import Noel.Program.WP

/-! Physical safety of a closed pool is separate from logical derivability.
The main thread stays at index zero. Forks append at the end. -/
namespace Noel
open Iris.Std Connectives
open scoped Noel.Logic
open Noel.Vault

namespace Language
variable (L : Language)

inductive PoolStep : List L.Expr → L.State → List L.Expr → L.State → Prop
  | schedule {e s e' s' fs} (pre post : List L.Expr) (h : L.step e s e' s' fs) :
      PoolStep (pre ++ e :: post) s ((pre ++ e' :: post) ++ fs) s'

inductive Reach (ts : List L.Expr) (s : L.State) : List L.Expr → L.State → Prop
  | refl : Reach ts s ts s
  | more {us u vs v} : Reach ts s us u → L.PoolStep us u vs v → Reach ts s vs v

structure Safe (e : L.Expr) (s : L.State) (φ : L.Val → Prop) : Prop where
  progress : ∀ {ts t}, L.Reach [e] s ts t → ∀ a ∈ ts, (∃ v, L.toVal a = some v) ∨ L.Reducible a t
  result : ∀ {a ts t v}, L.Reach [e] s (a :: ts) t → L.toVal a = some v → φ v

abbrev Config := List L.Expr × L.State

/-- The successor is the smaller argument for Lean's accessibility predicate. -/
def Descends (next current : L.Config) : Prop :=
  L.PoolStep current.1 current.2 next.1 next.2

/-- Every schedule is safe and admits only finitely many pool steps. -/
structure Total (e : L.Expr) (s : L.State) (φ : L.Val → Prop) : Prop extends L.Safe e s φ where
  terminates : Acc L.Descends ([e], s)

end Language

variable {L : Language} {U R : Type} [RA R]
variable (S : Store U R) (w : World L (Assertion R))

def Initial (e : L.Expr) (s : L.State) (φ : L.Val → Prop) : Prop :=
  letI := S.updates
  ∃ r : Good R, (S.pool ⊤ ∗ₙ w.state s ∗ₙ
    wp w ⊤ e (fun v => Connectives.pure (φ v))).holds r

/-- Maintain a resource split for each finite prefix of every schedule. -/
theorem adequacy {e : L.Expr} {s : L.State} {φ : L.Val → Prop}
    (init : Initial S w e s φ) : L.Safe e s φ := by
  sorry -- GAP A1

def TotalInitial (e : L.Expr) (s : L.State) (φ : L.Val → Prop) : Prop :=
  letI := S.updates
  ∃ r : Good R, (S.pool ⊤ ∗ₙ w.state s ∗ₙ
    twp w ⊤ e (fun v => Connectives.pure (φ v))).holds r

theorem forgetTotal {e : L.Expr} {s : L.State} {φ : L.Val → Prop}
    (init : TotalInitial S w e s φ) : Initial S w e s φ := by
  letI := S.updates
  obtain ⟨r,h⟩ := init
  exact ⟨r,BI.sep_right (BI.sep_right (twp_implies_wp w ⊤ e _)) r h⟩

/-- The termination case needs a decreasing multiset of thread derivations.
The partial-correctness case uses the existing finite-prefix simulation. -/
theorem total_adequacy {e : L.Expr} {s : L.State} {φ : L.Val → Prop}
    (init : TotalInitial S w e s φ) : L.Total e s φ where
  toSafe := adequacy S w (forgetTotal S w init)
  terminates := by sorry -- GAP A2

end Noel
