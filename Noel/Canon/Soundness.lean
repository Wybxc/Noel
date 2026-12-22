import Noel.Canon.Closure
import Noel.Program.Rules

/-! Close a productive recursive group into ordinary specifications. -/
namespace Noel.Canon
open Iris.Std Connectives MaskedUpdate
open scoped Noel.Logic Noel.Fiber
variable {L : Language} {A I : Type} [BI A]

private theorem pure_sep_left {p : Prop} {P : A} :
    (Connectives.pure p ∗ₙ P) ⊢ₙ Connectives.pure p := by
  classical
  by_cases hp : p
  · exact BI.pure_intro hp
  · have h : (Connectives.pure p : A) ⊢ₙ P -∗ₙ Connectives.pure p :=
      BI.pure_spec.mpr (fun hp' _ => False.elim (hp hp'))
    exact BI.wand_elim h

private theorem use_pure_and {p : Prop} {P Q : A} (h : p → P ⊢ₙ Q) :
    (Connectives.pure p ∧ₙ P) ⊢ₙ Q := by
  classical
  by_cases hp : p
  · exact Complete.trans BI.and_elim_r (h hp)
  · exact Complete.trans BI.and_elim_l
      (BI.pure_spec.mpr (fun hp' _ => False.elim (hp hp')))

private theorem into_left {P Q R : A} (h : P ⊢ₙ Q) : P ⊢ₙ Q ∨ₙ R :=
  Complete.trans h BI.or_intro_l

private theorem into_right {P Q R : A} (h : P ⊢ₙ Q) : P ⊢ₙ R ∨ₙ Q :=
  Complete.trans h BI.or_intro_r

/-- Monotonicity of the context rule, usable independently of the other layers. -/
theorem bindLayer_mono {X Y : Family L A} (h : FP.Below X Y) :
    FP.Below (bindLayer X) (bindLayer Y) := by
  intro q
  change Fiber.existsF _ q ⊢ₙ Fiber.existsF _ q
  apply Fiber.exists_mono
  apply Fiber.exists_mono
  apply Fiber.exists_mono
  rintro ⟨⟨⟨q', K⟩, e⟩, P⟩
  exact BI.and_intro BI.and_elim_l
    (Complete.trans BI.and_elim_r
      (BI.sep_mono (h ⟨q'.mask, e, P⟩)
        (BI.all_mono fun v => BI.wand_right (h ⟨q'.mask, K (L.ofVal v), q'.post⟩))))

variable [MaskedUpdate A] (w : World L A)

private theorem layer_mono (S : Family L A) : FP.Mono (layer w S) := by
  intro X Y hXY q
  unfold layer
  refine BI.or_elim BI.or_intro_l ?_
  refine BI.or_elim ?_ ?_
  · exact into_right (into_left (Complete.refl (P := wp w q.mask q.expr q.post)))
  refine BI.or_elim ?_ ?_
  · refine into_right (into_right (into_left ?_))
    exact MaskedUpdate.mono (hXY q)
  refine BI.or_elim ?_ ?_
  · refine into_right (into_right (into_right (into_left ?_)))
    exact bindLayer_mono hXY q
  · refine into_right (into_right (into_right (into_right ?_)))
    exact step_mono w hXY q

/-- A family closed under bind can advance a bind whose premises can each advance. -/
theorem bindLayer_step {C : Family L A}
    (hbindC : FP.Below (bindLayer C) C) :
    FP.Below (bindLayer (fun q => C q ∧ₙ stepWP w C q)) (stepWP w C) := by
  intro q
  rcases q with ⟨E, ex, Q⟩
  dsimp only [bindLayer, Fiber.existsF]
  refine BI.some_elim fun K => ?_
  refine BI.some_elim fun e => ?_
  refine BI.some_elim fun P => ?_
  refine use_pure_and ?_
  intro hp
  obtain ⟨hKp, hq⟩ := hp
  subst ex
  let D : Family L A := fun q => C q ∧ₙ stepWP w C q
  let W : A := all fun v => P v -∗ₙ D ⟨E, K (L.ofVal v), Q⟩
  change D ⟨E, e, P⟩ ∗ₙ W ⊢ₙ stepWP w C ⟨E, K e, Q⟩
  cases hv : L.toVal e with
  | some v =>
      have he : L.ofVal v = e := L.of_to hv
      subst e
      let qT : Query L A := ⟨E, K (L.ofVal v), Q⟩
      have hDsrc : D ⟨E, L.ofVal v, P⟩ ⊢ₙ shift E E (P v) := by
        refine Complete.trans BI.and_elim_r ?_
        have hstep : stepWP w C ⟨E, L.ofVal v, P⟩ = shift E E (P v) := by
          rw [stepWP_eq]
          simp only [L.to_of]
        rw [hstep]
        exact Complete.refl
      have h1 : D ⟨E, L.ofVal v, P⟩ ∗ₙ W ⊢ₙ shift E E (P v) ∗ₙ W :=
        BI.sep_mono hDsrc Complete.refl
      refine Complete.trans h1 ?_
      refine Complete.trans
        (MaskedUpdate.frame_right (E := E) (F := E) (P := P v) (R := W)) ?_
      refine Complete.trans (MaskedUpdate.mono ?_) (absorb_stepWP w C qT)
      have hWv : W ⊢ₙ P v -∗ₙ D qT := BI.all_elim v
      have hPvD : P v ∗ₙ W ⊢ₙ D qT :=
        Complete.trans (BI.sep_mono Complete.refl hWv)
          (Complete.trans BI.sep_symm (BI.wand_elim Complete.refl))
      exact Complete.trans hPvD BI.and_elim_r
  | none =>
      have hn : L.toVal e = none := hv
      have hnK : L.toVal (K e) = none := hKp.nonvalue hn
      have hsim : stepWP w C ⟨E, e, P⟩ ∗ₙ W ⊢ₙ stepWP w C ⟨E, K e, Q⟩ := by
        rw [stepWP_eq, stepWP_eq]
        simp only [hn, hnK]
        let Src : L.State → A := fun s =>
          Connectives.pure (L.Reducible e s) ∧ₙ
            all fun e' => all fun s' => all fun fs =>
              Connectives.pure (L.step e s e' s' fs) →ₙ
                shift ∅ E (w.state s' ∗ₙ C ⟨E, e', P⟩ ∗ₙ children w C fs)
        let Tgt : L.State → A := fun s =>
          Connectives.pure (L.Reducible (K e) s) ∧ₙ
            all fun t => all fun s' => all fun fs =>
              Connectives.pure (L.step (K e) s t s' fs) →ₙ
                shift ∅ E (w.state s' ∗ₙ C ⟨E, t, Q⟩ ∗ₙ children w C fs)
        change (all fun s => w.state s -∗ₙ shift E ∅ (Src s)) ∗ₙ W ⊢ₙ
          (all fun s => w.state s -∗ₙ shift E ∅ (Tgt s))
        have hBind (a : L.Expr) : C ⟨E, a, P⟩ ∗ₙ W ⊢ₙ C ⟨E, K a, Q⟩ := by
          refine Complete.trans ?_ (hbindC ⟨E, K a, Q⟩)
          dsimp only [bindLayer, Fiber.existsF]
          refine BI.witness K ?_
          refine BI.witness a ?_
          refine BI.witness P ?_
          refine BI.and_intro (BI.pure_intro ⟨hKp, rfl⟩) ?_
          refine BI.sep_mono Complete.refl ?_
          apply BI.all_intro
          intro v
          apply BI.wand_intro
          have hWv : W ⊢ₙ P v -∗ₙ D ⟨E, K (L.ofVal v), Q⟩ := BI.all_elim v
          exact Complete.trans (BI.sep_mono hWv Complete.refl)
            (Complete.trans (BI.wand_elim Complete.refl) BI.and_elim_l)
        apply BI.all_intro
        intro s
        apply BI.wand_intro
        have hOpen :
            (((all fun s => w.state s -∗ₙ shift E ∅ (Src s)) ∗ₙ W) ∗ₙ w.state s) ⊢ₙ
              shift E ∅ (Src s) ∗ₙ W := by
          have hEq :
              (((all fun s => w.state s -∗ₙ shift E ∅ (Src s)) ∗ₙ W) ∗ₙ w.state s) =
                (((all fun s => w.state s -∗ₙ shift E ∅ (Src s)) ∗ₙ w.state s) ∗ₙ W) := by
            ac_rfl
          refine Complete.trans (BI.entails_of_eq hEq) ?_
          have hAllState :
              (all fun s => w.state s -∗ₙ shift E ∅ (Src s)) ∗ₙ w.state s ⊢ₙ
                shift E ∅ (Src s) :=
            Complete.trans (BI.sep_left (BI.all_elim s) (R := w.state s))
              (BI.wand_elim Complete.refl)
          exact BI.sep_mono hAllState Complete.refl
        refine Complete.trans hOpen ?_
        refine Complete.trans
          (MaskedUpdate.frame_right (E := E) (F := ∅) (P := Src s) (R := W)) ?_
        refine MaskedUpdate.mono ?_
        refine BI.and_intro ?_ ?_
        · have hSrcRed : Src s ⊢ₙ Connectives.pure (L.Reducible e s) := by
            dsimp only [Src]
            exact BI.and_elim_l
          have hWTrue : W ⊢ₙ Connectives.pure True := BI.pure_intro trivial
          have hp : Src s ∗ₙ W ⊢ₙ Connectives.pure (L.Reducible e s) :=
            Complete.trans (BI.sep_mono hSrcRed hWTrue) pure_sep_left
          refine Complete.trans hp (BI.pure_mono ?_)
          intro hr
          rcases hr with ⟨e', s', fs, hst⟩
          exact ⟨K e', s', fs, hKp.lift hst⟩
        · apply BI.all_intro
          intro t
          apply BI.all_intro
          intro s'
          apply BI.all_intro
          intro fs
          apply BI.pure_imp
          intro hstepK
          obtain ⟨e', hteq, hstepA⟩ := hKp.reflect hn hstepK
          subst t
          have hSrcStep : Src s ⊢ₙ
              shift ∅ E (w.state s' ∗ₙ C ⟨E, e', P⟩ ∗ₙ children w C fs) := by
            dsimp only [Src]
            refine Complete.trans BI.and_elim_r ?_
            refine Complete.trans (BI.all_elim e') ?_
            refine Complete.trans (BI.all_elim s') ?_
            refine Complete.trans (BI.all_elim fs) ?_
            exact Complete.trans (BI.and_intro Complete.refl (BI.pure_intro hstepA))
              (BI.imp_elim Complete.refl)
          have hFrame : Src s ∗ₙ W ⊢ₙ
              shift ∅ E (w.state s' ∗ₙ C ⟨E, e', P⟩ ∗ₙ children w C fs) ∗ₙ W :=
            BI.sep_mono hSrcStep Complete.refl
          refine Complete.trans hFrame ?_
          refine Complete.trans
            (MaskedUpdate.frame_right (E := ∅) (F := E)
              (P := w.state s' ∗ₙ C ⟨E, e', P⟩ ∗ₙ children w C fs) (R := W)) ?_
          refine MaskedUpdate.mono ?_
          have hbodyEq :
              ((w.state s' ∗ₙ C ⟨E, e', P⟩ ∗ₙ children w C fs) ∗ₙ W) =
                (w.state s' ∗ₙ ((C ⟨E, e', P⟩ ∗ₙ W) ∗ₙ children w C fs)) := by
            ac_rfl
          refine Complete.trans (BI.entails_of_eq hbodyEq) ?_
          exact BI.sep_mono Complete.refl
            (BI.sep_mono (hBind e') Complete.refl)
      exact Complete.trans (BI.sep_mono BI.and_elim_r Complete.refl) hsim

/-- Use the pre-fixed family sat ∧ stepWP sat, then coinduct. -/
theorem sound (S : Family L A) (h : FP.Below S (stepWP w (sat w S))) :
    FP.Below S (FP.greatest (stepWP w)) := by
  let C : Family L A := sat w S
  have hroll : FP.Below (layer w S C) C := FP.rollLeast (layer_mono w S)
  have hroll' (q : Query L A) :
      (S q ∨ₙ wp w q.mask q.expr q.post ∨ₙ
        (Fiber.masked A).run Query.mask Query.mask C q ∨ₙ
        bindLayer C q ∨ₙ stepWP w C q) ⊢ₙ C q := hroll q
  have hS_C : FP.Below S C := fun q =>
    Complete.trans (into_left (Complete.refl (P := S q))) (hroll' q)
  have hwp_C (q : Query L A) :
      wp w q.mask q.expr q.post ⊢ₙ C q :=
    Complete.trans
      (into_right (into_left (Complete.refl (P := wp w q.mask q.expr q.post))))
      (hroll' q)
  have hshift_C (q : Query L A) :
      shift q.mask q.mask (C q) ⊢ₙ C q :=
    Complete.trans
      (into_right (into_right
        (into_left (Complete.refl (P := shift q.mask q.mask (C q))))))
      (hroll' q)
  have hbind_C : FP.Below (bindLayer C) C := fun q =>
    Complete.trans
      (into_right (into_right (into_right
        (into_left (Complete.refl (P := bindLayer C q))))))
      (hroll' q)
  have hstep_C : FP.Below (stepWP w C) C := fun q =>
    Complete.trans
      (into_right (into_right (into_right (into_right
        (Complete.refl (P := stepWP w C q))))))
      (hroll' q)
  have hX_C : FP.Below (FP.greatest (stepWP w)) C := fun q =>
    Complete.trans (BI.entails_of_eq (wp_eq w q.mask q.expr q.post).symm)
      (hwp_C q)
  let D : Family L A := fun q => C q ∧ₙ stepWP w C q
  have hD : FP.Below (layer w S D) D := by
    intro q
    change (S q ∨ₙ wp w q.mask q.expr q.post ∨ₙ
      (Fiber.masked A).run Query.mask Query.mask D q ∨ₙ
      bindLayer D q ∨ₙ stepWP w D q) ⊢ₙ C q ∧ₙ stepWP w C q
    refine BI.or_elim ?_ ?_
    · exact BI.and_intro (hS_C q) (h q)
    refine BI.or_elim ?_ ?_
    · refine BI.and_intro (hwp_C q) ?_
      exact Complete.trans (wp_unfold w q.mask q.expr q.post).mp
        (step_mono w hX_C q)
    refine BI.or_elim ?_ ?_
    · refine BI.and_intro ?_ ?_
      · exact Complete.trans (MaskedUpdate.mono BI.and_elim_l) (hshift_C q)
      · exact Complete.trans (MaskedUpdate.mono BI.and_elim_r)
          (absorb_stepWP w C q)
    refine BI.or_elim ?_ ?_
    · refine BI.and_intro ?_ ?_
      · exact Complete.trans
          (bindLayer_mono (fun r => BI.and_elim_l) q) (hbind_C q)
      · exact bindLayer_step w hbind_C q
    · have hs : stepWP w D q ⊢ₙ stepWP w C q :=
        step_mono w (fun r => BI.and_elim_l) q
      exact BI.and_intro (Complete.trans hs (hstep_C q)) hs
  have hC_D : FP.Below C D := FP.induct (F := layer w S) hD
  have hC_FC : FP.Below C (stepWP w C) := fun q =>
    Complete.trans (hC_D q) BI.and_elim_r
  have hC_X : FP.Below C (FP.greatest (stepWP w)) :=
    FP.coinduct (F := stepWP w) hC_FC
  exact fun q => Complete.trans (hS_C q) (hC_X q)

theorem wp_group (d : I → Entry L A)
    (body : ∀ i, (d i).pre ⊢ₙ stepWP w (Canon.sat w (Canon.seed d)) (d i).query)
    (i : I) :
    (d i).pre ⊢ₙ wp w (d i).query.mask (d i).query.expr (d i).query.post := by
  rw [wp_eq]
  have h : FP.Below (seed d) (stepWP w (sat w (seed d))) :=
    (Fiber.existsAlong_adj _ _ _).mpr body
  exact (Fiber.existsAlong_adj _ _ _).mp (sound w (seed d) h) i

end Noel.Canon
