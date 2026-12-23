import Noel.Canon.Compatibility

/-! Close a productive recursive group into ordinary specifications. -/
namespace Noel.Canon
open Jingle.Std Connectives MaskedUpdate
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

/-- Monotonicity of the context rule, usable independently of the other layers. -/
theorem bindLayer_mono {X Y : Family L A} (h : FP.Below X Y) :
    FP.Below (bindLayer X) (bindLayer Y) := by
  intro q
  unfold bindLayer
  refine BI.some_elim fun K => BI.some_elim fun e => BI.some_elim fun P => ?_
  refine BI.witness K (BI.witness e (BI.witness P ?_))
  exact BI.and_intro BI.and_elim_l
    (Complete.trans BI.and_elim_r
      (BI.sep_mono (h ⟨q.mask, e, P⟩)
        (BI.all_mono fun v => BI.wand_right (h ⟨q.mask, K (L.ofVal v), q.post⟩))))

variable [MaskedUpdate A] (w : World L A)

/-- A family closed under bind can advance a bind whose premises can each advance. -/
theorem bindLayer_step {C : Family L A}
    (hbindC : FP.Below (bindLayer C) C) :
    FP.Below (bindLayer (fun q => C q ∧ₙ stepWP w C q)) (stepWP w C) := by
  intro q
  rcases q with ⟨E, ex, Q⟩
  dsimp only [bindLayer]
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
          rw [stepWP]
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
        rw [stepWP, stepWP]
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
          dsimp only [bindLayer]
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

theorem bindOK : Compatible (stepWP w) bindLayer :=
  ⟨fun _ _ h => bindLayer_mono h, fun _ h => bindLayer_step w h⟩

theorem rulesOK : Compatible (stepWP w) (rules w) :=
  (knownOK w).merge ((maskOK w).merge ((bindOK w).merge (stepRule (step_mono w))))

theorem includesWP {S : Family L A} : FP.Below (FP.greatest (stepWP w)) (sat w S) :=
  fun q => Complete.trans BI.or_intro_l (rules_le (rulesOK w).mono S q)

/-- A productive group closes to exactly the ordinary WP for every query. -/
theorem checkedClosure (S : Family L A)
    (progress : FP.Below S (stepWP w (sat w S))) :
    sat w S = FP.greatest (stepWP w) := by
  funext q
  exact Complete.antisymm ((rulesOK w).sound S progress q) (includesWP w q)

/-- A proof environment changes the judgment precisely when it includes
a claim that does not yet hold in the ordinary semantics. -/
theorem conservative (S : Family L A) :
    sat w S = FP.greatest (stepWP w) ↔ FP.Below S (FP.greatest (stepWP w)) := by
  constructor
  · intro eq
    rw [← eq]
    exact seed_le (rulesOK w).mono S
  · intro h
    exact checkedClosure w S (fun q => Complete.trans (h q)
      (Complete.trans (FP.unroll (step_mono w) q) (step_mono w (includesWP w) q)))

theorem emptyClosure :
    sat w (fun _ => Connectives.pure False) = FP.greatest (stepWP w) :=
  (conservative w _).mpr fun _ => BI.pure_spec.mpr fun h _ => h.elim

theorem sound (S : Family L A) (h : FP.Below S (stepWP w (sat w S))) :
    FP.Below S (FP.greatest (stepWP w)) :=
  (conservative w S).mp (checkedClosure w S h)

theorem wp_group (d : I → Entry L A)
    (body : ∀ i, (d i).pre ⊢ₙ stepWP w (Canon.sat w (Canon.seed d)) (d i).query)
    (i : I) :
    (d i).pre ⊢ₙ wp w (d i).query.mask (d i).query.expr (d i).query.post := by
  have h : FP.Below (seed d) (stepWP w (sat w (seed d))) :=
    (Fiber.existsAlong_adj _ _ _).mpr body
  exact (Fiber.existsAlong_adj _ _ _).mp (sound w (seed d) h) i

end Noel.Canon
