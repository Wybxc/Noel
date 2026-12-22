import Noel.Carol.Tactics

namespace Noel.Tests.Hypotheses
open Iris.BI Iris.Std Noel.Carol Noel.Canon
open scoped Carol.Local
variable {L : Language} {A : Type} [Noel.BI A] [MaskedUpdate A] [Persistence A] [Noel.Affine A]
variable (w : World L A) (E : CoPset) (e : L.Expr) (Q : L.Val → A)

library w where
  /-- A finished theorem can be used in a local proof. -/
  theorem enter :
      (closed w => WP e @ E { v => Q v }) ⊢ WP e @ E { v => Q v } := by
    iintro H
    wp_apply H using [] as v Hq
    iexact Hq

  /-- The reverse use would export a pending callback. -/
  example :
      WP e @ E { v => Q v } ∗ (closed w => WP e @ E { v => Q v }) ⊢
        (closed w => WP e @ E { v => Q v }) := by
    iintro ⟨Hlocal,H⟩
    fail_if_success wp_apply Hlocal using [] as v Hq
    wp_apply H using [] as v Hq
    iexact Hq

  example (p : L.Val → Prop) :
      ({ emp } e @ E { v => ⌜p v⌝ }) ⊢ WP e @ E { v => ⌜p v⌝ } := by
    iintro H
    wp_apply H using [] as v %hp
    ipureintro
    exact hp

  example [L.HasSeq] (k : L.Val → L.Expr) :
      WP (Local.seq e k) @ E { v => Q v } ⊢ WP (Local.seq e k) @ E { v => Q v } := by
    iintro H
    wp_apply H using [] as v Hq
    iexact Hq

end Noel.Tests.Hypotheses
