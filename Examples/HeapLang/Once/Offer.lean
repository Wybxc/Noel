import Noel.Ghost.Naming
import Noel.Carol.Recursion

/-! One higher-order job package, independent of the value representation,
the storage scheme and the instruction that transfers the input. -/
namespace Noel.HeapLang.Once
open Jingle.BI Carol
open scoped Carol.Local

/-- The winning consumer receives the named resource. The other receives
no linear resource. A name alone never suffices to call the job. -/
abbrev grant {A : Type} [Noel.BI A] [Persistence A] (names : A → A) : A := ∃ P, names P ∗ P

/-- The job's private precondition is existential. An ordinary assertion
family describes the result and any additional resources returned. -/
abbrev offer [c : Local.Logic] [Local.Calls c.lang]
    (names : Local.Assertion → Local.Assertion) (f : Local.Val)
    (Φ : Local.Val → Local.Val → Local.Assertion) : Local.Assertion :=
  ∃ P, □ names P ∗ □ ∀ n, { P } (f n) { v => Φ n v ∗ P }

theorem invoke [c : Local.Logic] [Local.Calls c.lang] [Noel.BIAffine Local.Assertion]
    (b : Ghost.Naming Local.Assertion) (Φ : Local.Val → Local.Val → Local.Assertion)
    (k : b.Key) (f n : Local.Val) :
    offer (b.names k) f Φ ∗ grant (b.names k) ⊢ WP (f n) { v => Φ n v ∗ grant (b.names k) } := by
  iintro ⟨⟨%P,#Hname,#Hjob⟩,%Q,Hreceipt,Hdata⟩
  ihave Hagree := b.agree k P Q $$ [$Hname $Hreceipt]
  icases Hagree with %eq
  subst Q
  wp_apply Hjob using [Hdata] as v ⟨HΦ,Hdata⟩
  iframe
  iexists P
  iframe ∗ #

end Noel.HeapLang.Once
