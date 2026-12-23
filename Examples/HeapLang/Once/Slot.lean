import Examples.Once.Offer
import Noel.HeapLang.Notation

/-! The slot's public contract mentions a receipt and a single linear
grant. The client never opens the slot invariant. Unit means empty and
a singleton node wraps a successful return, including a return of unit. -/
namespace Noel.HeapLang.Once
open Iris.BI Iris.Std Carol Noel.Once
open scoped Carol.Local

def tryRun (a f x : Val) : Expr :=
  .seq (.cas a f .unit) fun seen =>
    if seen = f then .seq (.call seen x) fun y => .ret (.node [y])
    else .ret .unit

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A] [Noel.Affine A]
variable {ρ : Code} {w : World (lang ρ) A}

abbrev claimed (names : A → A) (f seen : Val) : A :=
  if seen = f then grant names else emp

structure Slot (w : World (lang ρ) A) extends Ghost.Naming A where
  shared : Key → Val → Val → A
  take : closed w => ∀ k a f, shared k a f ⊢
    WP (Expr.cas a f .unit) { seen => claimed (names k) f seen }

variable (b : Slot w)

abbrev outcome (k : b.Key) (Φ : Val → A) (r : Val) : A :=
  ⌜r = .unit⌝ ∨ ∃ y, ⌜r = .node [y]⌝ ∗ Φ y ∗ grant (b.names k)

theorem winner (k : b.Key) (P : A) (Φ : Val → A) (r : Val) :
    □ b.names k P ∗ outcome b k Φ r ⊢
      ⌜r = .unit⌝ ∨ ∃ y, ⌜r = .node [y]⌝ ∗ Φ y ∗ P := by
  iintro ⟨#Hn,(%no | ⟨%y,%tag,HΦ,%Q,Hm,HQ⟩)⟩
  · ileft
    ipureintro
    exact no
  · ihave %eq := b.agree k P Q $$ [$Hn $Hm]
    subst Q
    iright
    iexists y
    iframe
    ipureintro
    exact tag

theorem tryRun_spec [LogicFor w] (Φ : Val → Val → A) (k : b.Key) (a f x : Val) :
    b.shared k a f ∗ offer (b.names k) f Φ ⊢
      WP (tryRun a f x) { r => outcome b k (Φ x) r } := by
  unfold tryRun
  iintro ⟨Hs,Hoffer⟩
  wp_apply (b.take k a f) using [Hs] as seen H
  by_cases h : seen = f
  · rw [ite_eq_left h,h]
    isimp only [claimed, h, ite_true] at H
    wp_apply (Noel.Once.invoke b.toNaming Φ k f x) using [Hoffer H] as v H
    wp_ret
    iright
    iexists v
    iframe
    ipureintro
    rfl
  · rw [ite_eq_right h]
    wp_ret
    ileft
    ipureintro
    rfl

end Noel.HeapLang.Once
