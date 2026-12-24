import Noel.Carol.Storage
import Noel.Carol.Updates
import Noel.Carol.Notation

/-! Apply a logically atomic operation to a client-owned invariant.
The invariant can index abstract states by a smaller client representation. -/
namespace Noel.Atomic
open Carol Jingle.Std Jingle.BI
open scoped Carol.Local

variable {s : Ghost.Signature} {L : Language} {X Y Z : Type}
variable {w : World L (iProp s)} {E : CoPset} {N : Namespace} {e : L.Expr}
variable {α : X → iProp s} {β : X → Y → iProp s} {result : X → Y → L.Val}

abbrev sharedState (α : X → iProp s) (view : Z → X) (R : Z → iProp s) : iProp s :=
  ∃ z, α (view z) ∗ R z

/-- A retry restores both the invariant and the client's private resource.
Only a commit may spend that resource or update the client's ghost state. -/
theorem Triple.invariant {F run : CoPset}
    (spec : emp ⊢ Triple w E F e α β result run)
    (sub : nclose N ⊆ E) (inner : F ⊆ E \ nclose N)
    (view : Z → X) (R : Z → iProp s)
    {C : iProp s} {Q : L.Val → iProp s}
    (commit : ∀ z y, β (view z) y ∗ R z ∗ C ⊢
      |={E \ nclose N}=> sharedState α view R ∗ Q (result (view z) y)) :
    inv N (sharedState α view R) ∗ C ⊢ wp w run e Q := by
  apply Triple.apply (Complete.trans spec (Triple.weakenInner inner))
  iintro ⟨#Hi,HC⟩
  imod (inv_open sub (sharedState α view R)) $$ Hi with ⟨⟨%z,Ha,HR⟩,Hclose⟩
  imodintro
  iexists (view z)
  iframe Ha
  isplit
  · iintro Ha
    imod Hclose $$ [Ha HR] with _
    · iexists z
      iframe
    imodintro
    iframe ∗ #
  · iintro %y Hb
    imod (commit z y) $$ [Hb HR HC] with ⟨Hback,HQ⟩
    · iframe
    imod Hclose $$ Hback with _
    imodintro
    iexact HQ

end Noel.Atomic
