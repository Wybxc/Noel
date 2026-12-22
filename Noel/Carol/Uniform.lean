import Noel.Carol.Tactics

/-! Bind the WP interpretation once at a library boundary. A nested binder
always selects the specified world and its own stage. There is no default
instance of Ambient that could silently export a pending callback. -/
namespace Noel.Carol
open Canon Iris.BI Iris.Std
open scoped Local

class Ambient {L : Language} {A : Type} (w : World L A) where
  stage : Stage w

abbrev Ambient.context {L : Language} {A : Type} {w : World L A}
    [Noel.BI A] [Persistence A] [MaskedUpdate A] (c : Ambient w) : Local.Logic :=
  Local.ofStage c.stage

abbrev inWorld {L : Language} {A : Type} (w : World L A) : Ambient w := ⟨.closed⟩

scoped macro "uniform " w:term:max " => " goal:term : term =>
  `(∀ [ctx : Ambient $w], letI := ctx.context; $goal)

/-- In a concrete language the surrounding Logic already fixes the world. -/
abbrev currentWorld [c : Local.Logic] := c.world

scoped macro "uniform" " => " goal:term : term =>
  `(uniform currentWorld => $goal)

scoped macro "wp_library" : tactic =>
  `(tactic| (intro c; letI := Ambient.context c))

/-- Expose same-mask updates using `iapply wp_update` after introducing resources. -/
theorem wp_update [c : Local.Logic] {a : Local.Expr} {P : Local.Val → Local.Assertion}
    {F : CoPset} :
    (|={F}=> WP a @ F { v => P v }) ⊢ WP a @ F { v => P v } :=
  c.stage.absorb

/-- Close a family of library proofs after its physical entry steps.
The body and its recursive callback share one ambient interpretation. -/
theorem recursive_spec {L : Language} {A I : Type} [Noel.BI A] [Persistence A]
    [MaskedUpdate A] (w : World L A) (E : CoPset)
    (f body : I → L.Expr) (P : I → A) (Q : I → L.Val → A)
    (progress : ∀ i, L.PureStep (f i) (body i))
    (check : uniform w => ∀ i, (□ ∀ j, { P j } (f j) @ E { v => Q j v }) ∗ P i ⊢
      WP (body i) @ E { v => Q i v })
    (i : I) :
    letI := Local.ofWorld w
    P i ⊢ WP (f i) @ E { v => Q i v } :=
  Canon.recursive w E f body P Q progress (fun σ => @check ⟨σ⟩) i

/-- A loop with one entry has a single recursive contract. No dummy
argument or binder appears in the specification seen by the loop body. -/
theorem loop_spec {L : Language} {A : Type} [Noel.BI A] [Persistence A]
    [MaskedUpdate A] (w : World L A) (E : CoPset) (e body : L.Expr)
    (P : A) (Q : L.Val → A) (progress : L.PureStep e body)
    (check : uniform w => (□ { P } e @ E { v => Q v }) ∗ P ⊢
      WP body @ E { v => Q v }) :
    letI := Local.ofWorld w
    P ⊢ WP e @ E { v => Q v } := by
  refine recursive_spec w E (fun _ : Unit => e) (fun _ => body)
    (fun _ => P) (fun _ => Q) (fun _ => progress) ?_ ()
  intro ctx _
  refine Complete.trans (Noel.BI.sep_left ?_) (@check ctx)
  exact Noel.BI.and_intro Noel.BI.and_elim_l
    (Complete.trans Noel.BI.and_elim_r (Persistence.mono (Noel.BI.all_elim ())))

end Noel.Carol
