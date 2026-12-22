import Noel.Core.BI.Base

/-! A client can use a named assertion without knowing the implementation
of the name or the representation of the assertion. -/
namespace Noel.Ghost
open scoped Noel.Logic

structure Naming (A : Type) [BI A] where
  Key : Type
  names : Key → A → A
  agree : ∀ k P Q, names k P ∗ₙ names k Q ⊢ₙ Connectives.pure (P = Q)

end Noel.Ghost
