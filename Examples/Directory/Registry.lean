import Examples.Directory.Catalog
import Noel.Carol.Storage
import Noel.Carol.Tactics

/-! The reusable callback contract stays inside the registry. A caller
keeps the linear resource needed to invoke the callback. -/
namespace Noel.Registry.Catalog
open Ghost Carol Jingle.BI Jingle.Std
open scoped Carol.Local

def ns : Namespace := nroot.@(71 : Nat)

abbrev record (k : Name Entry) (P X : A) : A :=
  inv ns (saved k P ∗ □ X)

theorem save (k : Name Entry) (P X : A) :
    saved k P ∗ □ X ⊢ |={⊤}=> record k P X :=
  inv_alloc ⊤ ns (saved k P ∗ □ X)

theorem read (k : Name Entry) (P X : A) :
    record k P X ⊢ |={⊤}=> saved k P ∗ □ X := by
  iintro Hr
  iinv Hr with ⟨#Hk,#HX⟩ Hclose
  imod Hclose $$ [] with _
  · iframe #
  imodintro
  iframe #

end Noel.Registry.Catalog
