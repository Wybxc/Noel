import Noel.Canon.Soundness

/-! A program judgment may depend on a family of pending specifications.
An empty context computes directly to WP. Its equivalence to the same closure
used for open proofs lets all rules be proved just once. -/
namespace Noel.Canon
open Iris.Std Connectives
open scoped Noel.Logic

variable {L : Language} {A I : Type} {w : World L A}

/-- The world index prevents accidental reuse in a different interpretation.
A consumer may infer all three indices from a local instance. A supplied
world still participates in matching, including when two worlds share a carrier. -/
class inductive Hypotheses {L : semiOutParam Language} {A : semiOutParam Type}
    (_w : semiOutParam (World L A)) where
  | closed
  | under (S : Family L A)

variable [BI A] [MaskedUpdate A]

namespace Hypotheses
variable (σ : Hypotheses w) {E : CoPset} {e e' : L.Expr} {P Q : L.Val → A}

/-- Use a transparent closed case for program rules and proof-mode search. -/
abbrev judges (E : CoPset) (e : L.Expr) (Q : L.Val → A) : A :=
  match σ with
  | .closed => wp w E e Q
  | .under S => sat w S ⟨E,e,Q⟩

abbrev family : Family L A := fun q => σ.judges q.mask q.expr q.post

def assumptions : Family L A :=
  match σ with
  | .closed => fun _ => Connectives.pure False
  | .under S => S

theorem family_eq : σ.family = sat w σ.assumptions := by
  cases σ with
  | closed => exact (emptyClosure w).symm
  | under => rfl

private theorem admits : FP.Below (rules w σ.family) σ.family := by
  rw [σ.family_eq]
  exact rules_le (rulesOK w).mono _

/-- Completed specifications may be used under arbitrary assumptions. -/
theorem known : wp w E e P ⊢ₙ σ.judges E e P :=
  Complete.trans BI.or_intro_l (σ.admits ⟨E,e,P⟩)

theorem ret (v : L.Val) : Q v ⊢ₙ σ.judges E (L.ofVal v) Q :=
  Complete.trans (wp_return w v) σ.known

/-- The converse could export an unchecked assumption. -/
theorem introduce (q : Query L A) : stepWP w σ.family q ⊢ₙ σ.family q :=
  Complete.trans (BI.or_right (BI.or_right BI.or_intro_r)) (σ.admits q)

theorem pureStep (p : L.PureStep e e') : σ.judges E e' Q ⊢ₙ σ.judges E e Q :=
  Complete.trans (step_pure w σ.family p) (σ.introduce ⟨E,e,Q⟩)

theorem absorb : MaskedUpdate.shift E E (σ.judges E e Q) ⊢ₙ σ.judges E e Q :=
  Complete.trans (BI.or_right BI.or_intro_l) (σ.admits ⟨E,e,Q⟩)

/-- One copy of the continuation crosses the hole. -/
theorem cut {K : L.Expr → L.Expr} (ctx : L.IsCtx K) :
    σ.judges E e P ∗ₙ (all fun v => P v -∗ₙ σ.judges E (K (L.ofVal v)) Q) ⊢ₙ
      σ.judges E (K e) Q := by
  refine Complete.trans (BI.or_right (BI.or_right (BI.or_left ?_))) (σ.admits ⟨E,K e,Q⟩)
  refine BI.witness K (BI.witness e (BI.witness P ?_))
  exact BI.and_intro (BI.pure_intro ⟨ctx,rfl⟩) Complete.refl

theorem focus {a : L.Expr} {K : L.Expr → L.Expr} {k : L.Val → L.Expr}
    (frame : L.EvalFrame e a K k) :
    σ.judges E a P ∗ₙ (all fun v => P v -∗ₙ σ.judges E (k v) Q) ⊢ₙ σ.judges E e Q := by
  rw [← frame.fill]
  refine Complete.trans (BI.sep_right (BI.all_mono fun v => BI.wand_right ?_))
    (σ.cut frame.ctx)
  rcases frame.resume v with eq | step
  · rw [eq]
    exact Complete.refl
  · exact σ.pureStep step

theorem seqCut [L.HasSeq] {k : L.Val → L.Expr} :
    σ.judges E e P ∗ₙ (all fun v => P v -∗ₙ σ.judges E (k v) Q) ⊢ₙ σ.judges E (w.seq e k) Q :=
  σ.focus Language.EvalFrame.seq

theorem wand :
    σ.judges E e P ∗ₙ (all fun v => P v -∗ₙ Q v) ⊢ₙ σ.judges E e Q :=
  Complete.trans (BI.sep_right (BI.all_mono fun v => BI.wand_right (σ.ret v)))
    (σ.cut (K := id) ⟨fun h => h,fun h => h,fun _ h => ⟨_,rfl,h⟩⟩)

theorem transport {R : A} (h : ∀ v, P v ∗ₙ R ⊢ₙ Q v) :
    σ.judges E e P ∗ₙ R ⊢ₙ σ.judges E e Q :=
  Complete.trans (BI.sep_right (BI.all_intro fun v =>
    BI.wand_intro (Complete.trans BI.sep_symm (h v)))) σ.wand

theorem frame (R : A) : σ.judges E e Q ∗ₙ R ⊢ₙ σ.judges E e (fun v => Q v ∗ₙ R) :=
  σ.transport (fun _ => Complete.refl)

end Hypotheses

abbrev withEntries (w : World L A) (d : I → Entry L A) : Hypotheses w :=
  .under (seed d)

/-- The only assumptions available locally are the declared entries. -/
theorem assumeEntry (w : World L A) (d : I → Entry L A) (i : I) :
    (d i).pre ⊢ₙ (withEntries w d).judges (d i).query.mask (d i).query.expr (d i).query.post :=
  (Fiber.existsAlong_adj (fun j => (d j).query) (fun j => (d j).pre) (sat w (seed d))).mp
    (seed_le (rulesOK w).mono (seed d)) i

/-- An entire callback family is reusable in the group. Every invocation
still requires its declared spatial precondition. -/
theorem callbacks [Persistence A] (w : World L A) (d : I → Entry L A) :
    emp ⊢ₙ box (all fun i => (d i).pre -∗ₙ (withEntries w d).judges
      (d i).query.mask (d i).query.expr (d i).query.post) :=
  BI.and_intro Complete.refl (Complete.trans Persistence.unit
    (Persistence.mono (BI.all_intro fun i =>
      BI.wand_intro (Complete.trans BI.emp_sep.mp (assumeEntry w d i)))))

/-- Check the physical entry step before using the provider under the local hypotheses. -/
theorem guarded (w : World L A) (d : I → Entry L A) (body : I → L.Expr)
    (progress : ∀ i, L.PureStep (d i).query.expr (body i))
    (check : ∀ i, (d i).pre ⊢ₙ (withEntries w d).judges (d i).query.mask (body i) (d i).query.post)
    (i : I) : (d i).pre ⊢ₙ wp w (d i).query.mask (d i).query.expr (d i).query.post :=
  wp_group w d (fun j => Complete.trans (check j)
    (step_pure w (sat w (seed d)) (progress j))) i

/-- Single- and mutually recursive providers use one ordinary boxed callback
contract in the body, indexed by the argument (or the member and argument). -/
theorem recursive [Persistence A] (w : World L A) (E : CoPset)
    (f body : I → L.Expr) (P : I → A) (Q : I → L.Val → A)
    (progress : ∀ i, L.PureStep (f i) (body i))
    (check : ∀ (σ : Hypotheses w) i, box (all fun j => P j -∗ₙ σ.judges E (f j) (Q j)) ∗ₙ P i
      ⊢ₙ σ.judges E (body i) (Q i))
    (i : I) : P i ⊢ₙ wp w E (f i) (Q i) := by
  let d : I → Entry L A := fun j => ⟨⟨E,f j,Q j⟩,P j⟩
  refine guarded w d body progress (fun j => ?_) i
  exact Complete.trans BI.emp_sep.mpr
    (Complete.trans (BI.sep_left (callbacks w d)) (check (withEntries w d) j))

end Noel.Canon
