import Noel.Carol.Tactics

/-! Close a recursive group or a single loop using the uniform contract
proved by its provider. The physical step belongs to the language. -/
namespace Noel.Carol
open Canon Iris.BI Iris.Std
open scoped Local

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
