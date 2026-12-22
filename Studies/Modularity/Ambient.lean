import Noel.Carol.Tactics

/-! One lexical binder for concrete library rules. These probes deliberately
leave Noel.Carol.Local.Logic and the WP implementation unchanged. -/
namespace Noel.Study
open Carol Canon Iris.BI Iris.Std
open scoped Carol.Local

class Ambient {L : Language} {A : Type} (w : World L A) where
  stage : Stage w

abbrev Ambient.context {L : Language} {A : Type} {w : World L A}
    [Noel.BI A] [Persistence A] [MaskedUpdate A] (c : Ambient w) : Local.Logic :=
  Local.ofStage c.stage

abbrev inWorld {L : Language} {A : Type} (w : World L A) : Ambient w := ⟨.closed⟩

scoped macro "uniform " w:term:max " => " goal:term : term =>
  `(∀ [ctx : Ambient $w], letI := ctx.context; $goal)

scoped macro "wp_library" : tactic =>
  `(tactic| (intro c; letI := Ambient.context c))

section Rules
open scoped Noel.Logic

variable {A : Type} {L : Language} [Noel.BI A] [MaskedUpdate A]
  {w : World L A} (σ : Stage w) {E : CoPset} {e : L.Expr} {Q : L.Val → A}

/-- The family named by the ambient stage. -/
abbrev interpretation : Family L A := fun q => σ.run q.mask q.expr q.post

/-- A one-way introduction rule. In a local proof the converse fails. -/
theorem introduce (q : Query L A) :
    stepWP w (interpretation σ) q ⊢ₙ interpretation σ q := by
  cases σ with
  | closed =>
    have eq : interpretation (.closed : Stage w) = FP.greatest (stepWP w) :=
      funext fun t => wp_eq w t.mask t.expr t.post
    rw [eq]
    exact (FP.unfoldGreatest (step_mono w) q).mpr
  | under S =>
    apply Noel.BI.sForall_intro
    rintro _ ⟨Y,h,rfl⟩
    exact Complete.trans (Noel.BI.or_right (Noel.BI.or_right (Noel.BI.or_right
      (Noel.BI.or_right (step_mono w (FP.induct h) q))))) (h q)

theorem absorb :
    MaskedUpdate.shift E E (σ.run E e Q) ⊢ₙ σ.run E e Q := by
  cases σ with
  | closed => exact fupd_wp w
  | under S =>
    apply Noel.BI.sForall_intro
    rintro _ ⟨Y,h,rfl⟩
    exact Complete.trans (Noel.BI.or_right (Noel.BI.or_right (Noel.BI.or_left
      (MaskedUpdate.mono (FP.induct h ⟨E,e,Q⟩))))) (h ⟨E,e,Q⟩)

theorem frame (R : A) : σ.run E e Q ∗ₙ R ⊢ₙ σ.run E e (fun v => Q v ∗ₙ R) :=
  Complete.trans (Noel.BI.sep_right
    (Noel.BI.all_intro fun _ => Noel.BI.wand_intro Noel.BI.sep_symm)) σ.wand

/-- Public spelling for use before introducing the proof-mode context. -/
theorem wp_update [c : Local.Logic] {a : Local.Expr} {P : Local.Val → Local.Assertion}
    {F : CoPset} :
    (|={F}=> WP a @ F { v => P v }) ⊢ WP a @ F { v => P v } :=
  absorb c.stage

end Rules

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]

/- A local Logic already in scope must not capture either the callback
or the goal under the new binder. Both worlds have identical carriers. -/
example {L : Language} (w u : World L A) (e : L.Expr) (P : A) (Q : L.Val → A) :
    (letI := Local.ofWorld u
     uniform w => ({ P } e { y => Q y }) ∗ P ⊢ WP e { y => Q y }) =
    (∀ [c : Ambient w], iprop((P -∗ c.stage.run ⊤ e Q) ∗ P) ⊢ c.stage.run ⊤ e Q) := by
  fail_if_success
    have _ : (letI := Local.ofWorld u
              uniform w => ({ P } e { y => Q y }) ∗ P ⊢ WP e { y => Q y }) =
        (∀ [Ambient w], iprop((P -∗ wp u ⊤ e Q) ∗ P) ⊢ wp u ⊤ e Q) := rfl
  rfl

end Noel.Study
