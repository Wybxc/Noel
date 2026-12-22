import Noel.Canon.Soundness
import Noel.Program.Rules

/-! A higher-order provider proves one contract uniformly in the proof stage.
The closed instance is the ordinary WP. A recursive body may instantiate that
same theorem in a local closure, with no rule exporting a local assumption. -/
namespace Noel.Canon
open Iris.Std Connectives
open scoped Noel.Logic

variable {L : Language} {A I : Type} {w : World L A}

inductive Stage (w : World L A) where
  | closed
  | under (S : Family L A)

variable [BI A] [MaskedUpdate A]

/-- Keep the closed case transparent to proof-mode instance resolution. -/
abbrev Stage.run (σ : Stage w) (E : CoPset) (e : L.Expr) (Q : L.Val → A) : A :=
  match σ with
  | .closed => wp w E e Q
  | .under S => sat w S ⟨E,e,Q⟩

abbrev localStage (w : World L A) (d : I → Entry L A) : Stage w :=
  .under (seed d)

/-- The only assumption introduced locally is exactly a declared entry. -/
theorem assumeEntry (w : World L A) (d : I → Entry L A) (i : I) :
    (d i).pre ⊢ₙ (localStage w d).run (d i).query.mask (d i).query.expr (d i).query.post := by
  apply BI.sForall_intro
  rintro _ ⟨Y,h,rfl⟩
  exact Complete.trans (BI.or_left (BI.sExists_intro ⟨i,rfl,rfl⟩)) (h (d i).query)

/-- An entire callback family is reusable in its own stage. Every invocation
still requires its declared spatial precondition. -/
theorem callbacks [Persistence A] (w : World L A) (d : I → Entry L A) :
    emp ⊢ₙ box (all fun i => (d i).pre -∗ₙ (localStage w d).run
      (d i).query.mask (d i).query.expr (d i).query.post) :=
  BI.and_intro Complete.refl (Complete.trans Persistence.unit
    (Persistence.mono (BI.all_intro fun i =>
      BI.wand_intro (Complete.trans BI.emp_sep.mp (assumeEntry w d i)))))

/-- Check the physical entry step before using the provider in the local stage. -/
theorem guarded (w : World L A) (d : I → Entry L A) (body : I → L.Expr)
    (progress : ∀ i, L.PureStep (d i).query.expr (body i))
    (check : ∀ i, (d i).pre ⊢ₙ (localStage w d).run (d i).query.mask (body i) (d i).query.post)
    (i : I) : (d i).pre ⊢ₙ wp w (d i).query.mask (d i).query.expr (d i).query.post :=
  wp_group w d (fun j => Complete.trans (check j)
    (step_pure w (sat w (seed d)) (progress j))) i

/-- Single- and mutually recursive providers use one ordinary boxed callback
contract in the body, indexed by the argument (or the member and argument). -/
theorem recursive [Persistence A] (w : World L A) (E : CoPset)
    (f body : I → L.Expr) (P : I → A) (Q : I → L.Val → A)
    (progress : ∀ i, L.PureStep (f i) (body i))
    (check : ∀ (σ : Stage w) i, box (all fun j => P j -∗ₙ σ.run E (f j) (Q j)) ∗ₙ P i
      ⊢ₙ σ.run E (body i) (Q i))
    (i : I) : P i ⊢ₙ wp w E (f i) (Q i) := by
  let d : I → Entry L A := fun j => ⟨⟨E,f j,Q j⟩,P j⟩
  refine guarded w d body progress (fun j => ?_) i
  exact Complete.trans BI.emp_sep.mpr
    (Complete.trans (BI.sep_left (callbacks w d)) (check (localStage w d) j))

namespace Stage
variable (σ : Stage w) {E : CoPset} {e e' : L.Expr} {P Q : L.Val → A}

/-- Completed specifications may be used in either stage. -/
theorem known : wp w E e P ⊢ₙ σ.run E e P := by
  cases σ with
  | closed => exact Complete.refl
  | under S =>
    apply BI.sForall_intro
    rintro _ ⟨Y,h,rfl⟩
    exact Complete.trans (BI.or_right BI.or_intro_l) (h ⟨E,e,P⟩)

theorem ret (v : L.Val) : Q v ⊢ₙ σ.run E (L.ofVal v) Q :=
  Complete.trans (wp_return w v) σ.known

theorem pureStep (p : L.PureStep e e') : σ.run E e' Q ⊢ₙ σ.run E e Q := by
  cases σ with
  | closed => exact wp_pure_step w p
  | under S =>
    apply BI.sForall_intro
    rintro _ ⟨Y,h,rfl⟩
    refine Complete.trans ?_ (h ⟨E,e,Q⟩)
    apply BI.or_right
    apply BI.or_right
    apply BI.or_right
    apply BI.or_right
    exact Complete.trans (FP.induct h ⟨E,e',Q⟩) (step_pure w Y p)

/-- One copy of the continuation crosses the hole. -/
theorem cut {K : L.Expr → L.Expr} (ctx : L.IsCtx K) :
    σ.run E e P ∗ₙ (all fun v => P v -∗ₙ σ.run E (K (L.ofVal v)) Q) ⊢ₙ
      σ.run E (K e) Q := by
  cases σ with
  | closed => exact wp_cut w ctx
  | under S =>
    apply BI.sForall_intro
    rintro _ ⟨Y,h,rfl⟩
    refine Complete.trans ?_ (h ⟨E,K e,Q⟩)
    apply BI.or_right
    apply BI.or_right
    apply BI.or_right
    apply BI.or_left
    apply BI.witness K
    apply BI.witness e
    apply BI.witness P
    exact BI.and_intro (BI.pure_intro ⟨ctx,rfl⟩)
      (BI.sep_mono (FP.induct h ⟨E,e,P⟩)
        (BI.all_mono fun v => BI.wand_right (FP.induct h ⟨E,K (L.ofVal v),Q⟩)))

theorem focus {a : L.Expr} {K : L.Expr → L.Expr} {k : L.Val → L.Expr}
    (frame : L.EvalFrame e a K k) :
    σ.run E a P ∗ₙ (all fun v => P v -∗ₙ σ.run E (k v) Q) ⊢ₙ σ.run E e Q := by
  rw [← frame.fill]
  refine Complete.trans (BI.sep_right (BI.all_mono fun v => BI.wand_right ?_))
    (σ.cut frame.ctx)
  rcases frame.resume v with eq | step
  · rw [eq]
    exact Complete.refl
  · exact σ.pureStep step

theorem seqCut [L.HasSeq] {k : L.Val → L.Expr} :
    σ.run E e P ∗ₙ (all fun v => P v -∗ₙ σ.run E (k v) Q) ⊢ₙ σ.run E (w.seq e k) Q :=
  σ.focus Language.EvalFrame.seq

theorem wand :
    σ.run E e P ∗ₙ (all fun v => P v -∗ₙ Q v) ⊢ₙ σ.run E e Q :=
  Complete.trans (BI.sep_right (BI.all_mono fun v => BI.wand_right (σ.ret v)))
    (σ.cut (K := id) ⟨fun h => h,fun h => h,fun _ h => ⟨_,rfl,h⟩⟩)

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
    apply BI.sForall_intro
    rintro _ ⟨Y,h,rfl⟩
    exact Complete.trans (BI.or_right (BI.or_right (BI.or_right
      (BI.or_right (step_mono w (FP.induct h) q))))) (h q)

theorem absorb :
    MaskedUpdate.shift E E (σ.run E e Q) ⊢ₙ σ.run E e Q := by
  cases σ with
  | closed => exact fupd_wp w
  | under S =>
    apply BI.sForall_intro
    rintro _ ⟨Y,h,rfl⟩
    exact Complete.trans (BI.or_right (BI.or_right (BI.or_left
      (MaskedUpdate.mono (FP.induct h ⟨E,e,Q⟩))))) (h ⟨E,e,Q⟩)

/-- The context can select a different stage, mask and term at each point.
Transport uses only the linear continuation law inside that same stage. -/
def lifting (w : World L A) : Fiber.Lifting (Stage w × CoPset × L.Expr) L.Val A where
  run c Φ x := (c x).1.run (c x).2.1 (c x).2.2 fun v => Φ (x,v)
  subst _ _ _ := rfl
  transport := by
    intro Γ c P Q R h x
    exact Complete.trans (BI.sep_right (BI.all_intro fun v =>
      BI.wand_intro (Complete.trans BI.sep_symm (h (x,v))))) (c x).1.wand

theorem transport {R : A} (h : ∀ v, P v ∗ₙ R ⊢ₙ Q v) :
    σ.run E e P ∗ₙ R ⊢ₙ σ.run E e Q :=
  (lifting w).eval_transport (σ,E,e) h

theorem frame (R : A) : σ.run E e Q ∗ₙ R ⊢ₙ σ.run E e (fun v => Q v ∗ₙ R) :=
  σ.transport (fun _ => Complete.refl)

end Stage
end Noel.Canon
