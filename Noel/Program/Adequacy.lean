import Noel.Vault.Update
import Noel.Program.WP

/-! Physical safety of a closed pool is separate from logical derivability.
The main thread stays at index zero. Forks append at the end. -/
namespace Noel
open Iris.Std Connectives MaskedUpdate
open scoped Noel.Logic
open Noel.Vault

namespace Language
variable (L : Language)

inductive PoolStep : List L.Expr → L.State → List L.Expr → L.State → Prop
  | schedule {e s e' s' fs} (pre post : List L.Expr) (h : L.step e s e' s' fs) :
      PoolStep (pre ++ e :: post) s ((pre ++ e' :: post) ++ fs) s'

inductive Reach (ts : List L.Expr) (s : L.State) : List L.Expr → L.State → Prop
  | refl : Reach ts s ts s
  | more {us u vs v} : Reach ts s us u → L.PoolStep us u vs v → Reach ts s vs v

structure Safe (e : L.Expr) (s : L.State) (φ : L.Val → Prop) : Prop where
  progress : ∀ {ts t}, L.Reach [e] s ts t → ∀ a ∈ ts, (∃ v, L.toVal a = some v) ∨ L.Reducible a t
  result : ∀ {a ts t v}, L.Reach [e] s (a :: ts) t → L.toVal a = some v → φ v

abbrev Config := List L.Expr × L.State

/-- The successor is the smaller argument for Lean's accessibility predicate. -/
def Descends (next current : L.Config) : Prop :=
  L.PoolStep current.1 current.2 next.1 next.2

/-- Every schedule is safe and admits only finitely many pool steps. -/
structure Total (e : L.Expr) (s : L.State) (φ : L.Val → Prop) : Prop extends L.Safe e s φ where
  terminates : Acc L.Descends ([e], s)

end Language

variable {L : Language} {U R : Type} [RA R]
variable (S : Store U R) (w : World L (Assertion R))

def Initial (e : L.Expr) (s : L.State) (φ : L.Val → Prop) : Prop :=
  letI := S.updates
  ∃ r : Good R, (S.pool ⊤ ∗ₙ w.state s ∗ₙ
    wp w ⊤ e (fun v => Connectives.pure (φ v))).holds r

private theorem upd_holds {P : Assertion R} {r : Good R}
    (h : (BasicUpdate.upd P).holds r) : ∃ t : Good R, P.holds t := by
  unfold BasicUpdate.upd at h
  change (Assertion.update P).holds r at h
  unfold Assertion.update Assertion.up at h
  obtain ⟨a, ha, hall⟩ := h
  obtain ⟨f, hf⟩ := ha
  have ha_val : RA.valid a.val := by
    have hvr : RA.valid (RA.op a.val f) := by
      rw [hf]
      exact r.property
    exact RA.valid_left hvr
  have hua : RA.valid (RA.op a.val RA.unit) := by
    rw [RA.unit_r]
    exact ha_val
  obtain ⟨t, _, ht⟩ := hall RA.unit hua
  exact ⟨t, ht⟩

private theorem children_append (X : Family L (Assertion R)) (l₁ l₂ : List L.Expr) :
    children w X (l₁ ++ l₂) = (children w X l₁ ∗ₙ children w X l₂) := by
  induction l₁ with
  | nil =>
      simp only [List.nil_append]
      exact (BI.unit (P := children w X l₂)).symm
  | cons e l ih =>
      change (X ⟨⊤, e, w.forkPost⟩ ∗ₙ children w X (l ++ l₂)) =
        ((X ⟨⊤, e, w.forkPost⟩ ∗ₙ children w X l) ∗ₙ children w X l₂)
      rw [ih]
      exact (BI.assoc (P := X ⟨⊤, e, w.forkPost⟩)
        (Q := children w X l) (T := children w X l₂)).symm

private theorem children_split (X : Family L (Assertion R))
    (pre post : List L.Expr) (e : L.Expr) :
    children w X (pre ++ e :: post) =
      (children w X pre ∗ₙ (X ⟨⊤, e, w.forkPost⟩ ∗ₙ children w X post)) := by
  simpa [children] using children_append w X pre (e :: post)

private theorem masked_open_update {E : CoPset}
    {A R' Frame : Assertion R} (hopen : A ⊢ₙ S.shift E ∅ R') :
    (S.pool E ∗ₙ A ∗ₙ Frame) ⊢ₙ
      BasicUpdate.upd (S.pool ∅ ∗ₙ (R' ∗ₙ Frame)) := by
  have hAF : A ∗ₙ Frame ⊢ₙ S.shift E ∅ R' ∗ₙ Frame :=
    BI.sep_left hopen (R := Frame)
  have hPool : (S.pool E ∗ₙ (S.shift E ∅ R' ∗ₙ Frame)) ⊢ₙ
      BasicUpdate.upd (S.pool ∅ ∗ₙ (R' ∗ₙ Frame)) := by
    have hW : S.pool E ∗ₙ S.shift E ∅ R' ⊢ₙ
        BasicUpdate.upd (S.pool ∅ ∗ₙ R') := by
      change S.pool E ∗ₙ (S.pool E -∗ₙ BasicUpdate.upd (S.pool ∅ ∗ₙ R')) ⊢ₙ _
      exact Complete.trans BI.sep_symm (BI.wand_elim Complete.refl)
    have hFW : (S.pool E ∗ₙ (S.shift E ∅ R' ∗ₙ Frame)) =
        ((S.pool E ∗ₙ S.shift E ∅ R') ∗ₙ Frame) := by ac_rfl
    refine Complete.trans (BI.entails_of_eq hFW) ?_
    refine Complete.trans (BI.sep_mono hW Complete.refl) ?_
    refine Complete.trans
      (BasicUpdate.frame_right (P := S.pool ∅ ∗ₙ R') (R := Frame)) ?_
    exact BasicUpdate.mono (BI.entails_of_eq (BI.assoc))
  exact Complete.trans (BI.sep_right hAF) hPool

private theorem masked_step_update {E : CoPset}
    {A R' T Frame : Assertion R}
    (hopen : A ⊢ₙ S.shift E ∅ R')
    (hstep : R' ⊢ₙ S.shift ∅ E T) :
    (S.pool E ∗ₙ A ∗ₙ Frame) ⊢ₙ
      BasicUpdate.upd (S.pool E ∗ₙ T ∗ₙ Frame) := by
  have hOuter : (S.pool E ∗ₙ A ∗ₙ Frame) ⊢ₙ
      BasicUpdate.upd (S.pool ∅ ∗ₙ (R' ∗ₙ Frame)) :=
    masked_open_update S hopen
  have hStep : (S.pool ∅ ∗ₙ (R' ∗ₙ Frame)) ⊢ₙ
      BasicUpdate.upd (S.pool E ∗ₙ T ∗ₙ Frame) := by
    have hR : R' ∗ₙ Frame ⊢ₙ S.shift ∅ E T ∗ₙ Frame :=
      BI.sep_left hstep (R := Frame)
    have h1 : (S.pool ∅ ∗ₙ (R' ∗ₙ Frame)) ⊢ₙ
        S.pool ∅ ∗ₙ (S.shift ∅ E T ∗ₙ Frame) :=
      BI.sep_right hR
    have hW : S.pool ∅ ∗ₙ S.shift ∅ E T ⊢ₙ
        BasicUpdate.upd (S.pool E ∗ₙ T) := by
      change S.pool ∅ ∗ₙ (S.pool ∅ -∗ₙ BasicUpdate.upd (S.pool E ∗ₙ T)) ⊢ₙ _
      exact Complete.trans BI.sep_symm (BI.wand_elim Complete.refl)
    have h2 : (S.pool ∅ ∗ₙ (S.shift ∅ E T ∗ₙ Frame)) ⊢ₙ
        BasicUpdate.upd (S.pool E ∗ₙ (T ∗ₙ Frame)) := by
      have hAEq : (S.pool ∅ ∗ₙ (S.shift ∅ E T ∗ₙ Frame)) =
          ((S.pool ∅ ∗ₙ S.shift ∅ E T) ∗ₙ Frame) := by ac_rfl
      refine Complete.trans (BI.entails_of_eq hAEq) ?_
      refine Complete.trans (BI.sep_mono hW Complete.refl) ?_
      refine Complete.trans
        (BasicUpdate.frame_right (P := S.pool E ∗ₙ T) (R := Frame)) ?_
      exact BasicUpdate.mono (BI.entails_of_eq BI.assoc)
    exact Complete.trans h1 h2
  refine Complete.trans hOuter ?_
  refine Complete.trans (BasicUpdate.mono hStep) ?_
  exact BasicUpdate.trans

private theorem wp_consume_step [MU : MaskedUpdate (Assertion R)]
    (hMU : MU = S.updates) {E : CoPset} {e e' : L.Expr} {s s' : L.State}
    {fs : List L.Expr} {Post : L.Val → Assertion R} {Frame : Assertion R}
    (hstep : L.step e s e' s' fs) :
    (S.pool E ∗ₙ w.state s ∗ₙ (FP.greatest (stepWP w)) ⟨E, e, Post⟩ ∗ₙ Frame) ⊢ₙ
      BasicUpdate.upd (S.pool E ∗ₙ w.state s' ∗ₙ
        (FP.greatest (stepWP w)) ⟨E, e', Post⟩ ∗ₙ
        children w (FP.greatest (stepWP w)) fs ∗ₙ Frame) := by
  subst MU
  letI : MaskedUpdate (Assertion R) := S.updates
  let X : Family L (Assertion R) := FP.greatest (stepWP w)
  let Rbody : Assertion R :=
    Connectives.pure (L.Reducible e s) ∧ₙ
      all fun e'' => all fun s'' => all fun fs' =>
        Connectives.pure (L.step e s e'' s'' fs') →ₙ
          S.shift ∅ E (w.state s'' ∗ₙ X ⟨E, e'', Post⟩ ∗ₙ children w X fs')
  let A0 : Assertion R := w.state s ∗ₙ X ⟨E, e, Post⟩
  let T : Assertion R := w.state s' ∗ₙ X ⟨E, e', Post⟩ ∗ₙ children w X fs
  have hn : L.toVal e = none := L.no_value_step hstep
  have hopen : A0 ⊢ₙ S.shift E ∅ Rbody := by
    have hXeq : X ⟨E, e, Post⟩ ⊢ₙ stepWP w X ⟨E, e, Post⟩ :=
      (FP.unfoldGreatest (step_mono w) ⟨E, e, Post⟩).mp
    have h1 : A0 ⊢ₙ w.state s ∗ₙ stepWP w X ⟨E, e, Post⟩ :=
      BI.sep_mono Complete.refl hXeq
    refine Complete.trans h1 ?_
    rw [stepWP_eq]
    simp only [hn]
    change w.state s ∗ₙ (all fun s'' => w.state s'' -∗ₙ
      shift E ∅ (Connectives.pure (L.Reducible e s'') ∧ₙ
        all fun e'' => all fun s''' => all fun fs' =>
          Connectives.pure (L.step e s'' e'' s''' fs') →ₙ
            shift ∅ E (w.state s''' ∗ₙ X ⟨E, e'', Post⟩ ∗ₙ children w X fs')))
      ⊢ₙ shift E ∅ Rbody
    exact Complete.trans BI.sep_symm
      (Complete.trans (BI.sep_left (BI.all_elim s) (R := w.state s))
        (BI.wand_elim Complete.refl))
  have hstepR : Rbody ⊢ₙ S.shift ∅ E T := by
    refine Complete.trans BI.and_elim_r ?_
    refine Complete.trans (BI.all_elim e') ?_
    refine Complete.trans (BI.all_elim s') ?_
    refine Complete.trans (BI.all_elim fs) ?_
    exact Complete.trans (BI.and_intro Complete.refl (BI.pure_intro hstep))
      (BI.imp_elim Complete.refl)
  have hSrcEq : (S.pool E ∗ₙ w.state s ∗ₙ X ⟨E, e, Post⟩ ∗ₙ Frame) =
      (S.pool E ∗ₙ A0 ∗ₙ Frame) := by
    dsimp only [A0]
    ac_rfl
  have hTgtEq : (S.pool E ∗ₙ T ∗ₙ Frame) =
      (S.pool E ∗ₙ w.state s' ∗ₙ X ⟨E, e', Post⟩ ∗ₙ
        children w X fs ∗ₙ Frame) := by
    dsimp only [T]
    ac_rfl
  have hMain := masked_step_update S (E := E) (A := A0) (R' := Rbody)
    (T := T) (Frame := Frame) hopen hstepR
  refine Complete.trans (BI.entails_of_eq hSrcEq) ?_
  refine Complete.trans hMain ?_
  exact BasicUpdate.mono (BI.entails_of_eq hTgtEq)

private theorem wp_progress_open [MU : MaskedUpdate (Assertion R)]
    (hMU : MU = S.updates) {E : CoPset} {e : L.Expr} {s : L.State}
    {Post : L.Val → Assertion R} {Frame : Assertion R} {r : Good R}
    (h : (S.pool E ∗ₙ w.state s ∗ₙ (FP.greatest (stepWP w)) ⟨E, e, Post⟩ ∗ₙ Frame).holds r)
    (hn : L.toVal e = none) : L.Reducible e s := by
  subst MU
  letI : MaskedUpdate (Assertion R) := S.updates
  let X : Family L (Assertion R) := FP.greatest (stepWP w)
  let Rbody : Assertion R :=
    Connectives.pure (L.Reducible e s) ∧ₙ
      all fun e' => all fun s' => all fun fs =>
        Connectives.pure (L.step e s e' s' fs) →ₙ
          S.shift ∅ E (w.state s' ∗ₙ X ⟨E, e', Post⟩ ∗ₙ children w X fs)
  let A0 : Assertion R := w.state s ∗ₙ X ⟨E, e, Post⟩
  have hopen : A0 ⊢ₙ S.shift E ∅ Rbody := by
    have hXeq : X ⟨E, e, Post⟩ ⊢ₙ stepWP w X ⟨E, e, Post⟩ :=
      (FP.unfoldGreatest (step_mono w) ⟨E, e, Post⟩).mp
    have h1 : A0 ⊢ₙ w.state s ∗ₙ stepWP w X ⟨E, e, Post⟩ :=
      BI.sep_mono Complete.refl hXeq
    refine Complete.trans h1 ?_
    rw [stepWP_eq]
    simp only [hn]
    change w.state s ∗ₙ (all fun s'' => w.state s'' -∗ₙ
      shift E ∅ (Connectives.pure (L.Reducible e s'') ∧ₙ
        all fun e' => all fun s' => all fun fs =>
          Connectives.pure (L.step e s'' e' s' fs) →ₙ
            shift ∅ E (w.state s' ∗ₙ X ⟨E, e', Post⟩ ∗ₙ children w X fs)))
      ⊢ₙ shift E ∅ Rbody
    exact Complete.trans BI.sep_symm
      (Complete.trans (BI.sep_left (BI.all_elim s) (R := w.state s))
        (BI.wand_elim Complete.refl))
  have hSrcEq : (S.pool E ∗ₙ w.state s ∗ₙ X ⟨E, e, Post⟩ ∗ₙ Frame) =
      (S.pool E ∗ₙ A0 ∗ₙ Frame) := by
    dsimp only [A0]
    ac_rfl
  have hUpd0 := masked_open_update S (E := E) (A := A0)
    (R' := Rbody) (Frame := Frame) hopen
  have hUpd : (BasicUpdate.upd (S.pool ∅ ∗ₙ (Rbody ∗ₙ Frame))).holds r :=
    (Complete.trans (BI.entails_of_eq hSrcEq) hUpd0) r h
  obtain ⟨t, ht⟩ := upd_holds hUpd
  have hRF : (Rbody ∗ₙ Frame).holds t :=
    (BI.sep_right_affine (P := S.pool ∅) (Q := Rbody ∗ₙ Frame)) t ht
  have hR : Rbody.holds t :=
    (BI.sep_left_affine (P := Rbody) (Q := Frame)) t hRF
  have hp : ((Connectives.pure (L.Reducible e s) : Assertion R)).holds t :=
    (BI.and_elim_l (P := (Connectives.pure (L.Reducible e s) : Assertion R))
      (Q := all fun e' => all fun s' => all fun fs =>
        Connectives.pure (L.step e s e' s' fs) →ₙ
          S.shift ∅ E (w.state s' ∗ₙ X ⟨E, e', Post⟩ ∗ₙ children w X fs))) t hR
  exact hp

private def AdeqInv (φ : L.Val → Prop) (ts : List L.Expr) (t : L.State) : Prop :=
  letI : MaskedUpdate (Assertion R) := S.updates
  ∃ a rest, ts = a :: rest ∧ ∃ r : Good R,
    (S.pool ⊤ ∗ₙ w.state t ∗ₙ
      (FP.greatest (stepWP w)) ⟨⊤, a, fun v => Connectives.pure (φ v)⟩ ∗ₙ
      children w (FP.greatest (stepWP w)) rest).holds r

private theorem inv_initial {φ : L.Val → Prop} {e : L.Expr} {s : L.State}
    (init : Initial S w e s φ) : AdeqInv S w φ [e] s := by
  letI : MaskedUpdate (Assertion R) := S.updates
  rcases init with ⟨r, hr⟩
  let X : Family L (Assertion R) := FP.greatest (stepWP w)
  let Qmain : L.Val → Assertion R := fun v => Connectives.pure (φ v)
  have hEq : (S.pool ⊤ ∗ₙ w.state s ∗ₙ wp w ⊤ e Qmain) =
      (S.pool ⊤ ∗ₙ w.state s ∗ₙ X ⟨⊤, e, Qmain⟩) := by
    rw [wp_eq]
  have hLast : X ⟨⊤, e, Qmain⟩ ⊢ₙ X ⟨⊤, e, Qmain⟩ ∗ₙ children w X [] := by
    change X ⟨⊤, e, Qmain⟩ ⊢ₙ X ⟨⊤, e, Qmain⟩ ∗ₙ emp
    exact BI.sep_emp.mpr
  have hAdd : (S.pool ⊤ ∗ₙ w.state s ∗ₙ X ⟨⊤, e, Qmain⟩) ⊢ₙ
      (S.pool ⊤ ∗ₙ w.state s ∗ₙ X ⟨⊤, e, Qmain⟩ ∗ₙ children w X []) :=
    BI.sep_right (BI.sep_right hLast)
  have hFrom : (S.pool ⊤ ∗ₙ w.state s ∗ₙ wp w ⊤ e Qmain) ⊢ₙ
      (S.pool ⊤ ∗ₙ w.state s ∗ₙ X ⟨⊤, e, Qmain⟩ ∗ₙ children w X []) :=
    Complete.trans (BI.entails_of_eq hEq) hAdd
  refine ⟨e, [], rfl, r, ?_⟩
  exact hFrom r hr

private theorem reach_inv {φ : L.Val → Prop} {e : L.Expr} {s : L.State}
    {ts : List L.Expr} {t : L.State} (init : Initial S w e s φ)
    (hreach : L.Reach [e] s ts t) :
    AdeqInv S w φ ts t := by
  letI : MaskedUpdate (Assertion R) := S.updates
  let X : Family L (Assertion R) := FP.greatest (stepWP w)
  let Qmain : L.Val → Assertion R := fun v => Connectives.pure (φ v)
  induction hreach with
  | refl =>
      exact inv_initial S w init
  | @more us u vs v hprev hstep ih =>
      obtain ⟨a, rest, hus, r, hr⟩ := ih
      cases hstep with
      | @schedule e0 s0 e' s' fs pre post h =>
          cases pre with
          | nil =>
              simp only [List.nil_append] at hus
              injection hus with hae hrest
              subst a
              subst rest
              have hUpd : (BasicUpdate.upd (S.pool ⊤ ∗ₙ w.state v ∗ₙ
                  X ⟨⊤, e', Qmain⟩ ∗ₙ children w X fs ∗ₙ children w X post)).holds r :=
                (wp_consume_step S w (MU := S.updates) (hMU := rfl)
                  (E := ⊤) (e := e0) (e' := e') (s := u) (s' := v)
                  (fs := fs) (Post := Qmain) (Frame := children w X post) h) r hr
              obtain ⟨r', hr'⟩ := upd_holds hUpd
              have hEq : (S.pool ⊤ ∗ₙ w.state v ∗ₙ X ⟨⊤, e', Qmain⟩ ∗ₙ
                    children w X (post ++ fs)) =
                  (S.pool ⊤ ∗ₙ w.state v ∗ₙ X ⟨⊤, e', Qmain⟩ ∗ₙ
                    children w X fs ∗ₙ children w X post) := by
                rw [children_append w X post fs]
                ac_rfl
              have hrT : (S.pool ⊤ ∗ₙ w.state v ∗ₙ X ⟨⊤, e', Qmain⟩ ∗ₙ
                    children w X (post ++ fs)).holds r' :=
                (BI.entails_of_eq hEq.symm) r' hr'
              exact ⟨e', post ++ fs, rfl, r', hrT⟩
          | cons x pre' =>
              simp only [List.cons_append] at hus
              injection hus with hax hrest
              subst a
              subst rest
              let Frame : Assertion R :=
                X ⟨⊤, x, Qmain⟩ ∗ₙ (children w X pre' ∗ₙ children w X post)
              have hEqSrc :
                  (S.pool ⊤ ∗ₙ w.state u ∗ₙ X ⟨⊤, x, Qmain⟩ ∗ₙ
                    children w X (pre' ++ e0 :: post)) =
                  (S.pool ⊤ ∗ₙ w.state u ∗ₙ X ⟨⊤, e0, w.forkPost⟩ ∗ₙ Frame) := by
                dsimp only [Frame]
                rw [children_split w X pre' post e0]
                ac_rfl
              have hrConsume :
                  (S.pool ⊤ ∗ₙ w.state u ∗ₙ X ⟨⊤, e0, w.forkPost⟩ ∗ₙ Frame).holds r :=
                (BI.entails_of_eq hEqSrc) r hr
              have hUpd : (BasicUpdate.upd
                  (S.pool ⊤ ∗ₙ w.state v ∗ₙ X ⟨⊤, e', w.forkPost⟩ ∗ₙ
                    children w X fs ∗ₙ Frame)).holds r :=
                (wp_consume_step S w (MU := S.updates) (hMU := rfl)
                  (E := ⊤) (e := e0) (e' := e') (s := u) (s' := v)
                  (fs := fs) (Post := w.forkPost) (Frame := Frame) h) r hrConsume
              obtain ⟨r', hr'⟩ := upd_holds hUpd
              let rest' : List L.Expr := pre' ++ e' :: (post ++ fs)
              have hEqT :
                  (S.pool ⊤ ∗ₙ w.state v ∗ₙ X ⟨⊤, x, Qmain⟩ ∗ₙ children w X rest') =
                    (S.pool ⊤ ∗ₙ w.state v ∗ₙ X ⟨⊤, e', w.forkPost⟩ ∗ₙ
                      children w X fs ∗ₙ Frame) := by
                dsimp only [rest', Frame]
                rw [children_split w X pre' (post ++ fs) e',
                  children_append w X post fs]
                ac_rfl
              have hrT :
                  (S.pool ⊤ ∗ₙ w.state v ∗ₙ X ⟨⊤, x, Qmain⟩ ∗ₙ children w X rest').holds r' :=
                (BI.entails_of_eq hEqT.symm) r' hr'
              refine ⟨x, rest', ?_, r', hrT⟩
              dsimp only [rest']
              simp [List.append_assoc]

private theorem exists_split_mem {α : Type} {a : α} {l : List α}
    (h : a ∈ l) : ∃ pre post, l = pre ++ a :: post := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      rcases List.mem_cons.mp h with hax | htl
      · subst a
        exact ⟨[], xs, rfl⟩
      · obtain ⟨pre, post, hpre⟩ := ih htl
        exact ⟨x :: pre, post, by simp [hpre]⟩

private theorem adequacy_probe {e : L.Expr} {s : L.State} {φ : L.Val → Prop}
    (init : Initial S w e s φ) : L.Safe e s φ := by
  letI : MaskedUpdate (Assertion R) := S.updates
  let X : Family L (Assertion R) := FP.greatest (stepWP w)
  let Qmain : L.Val → Assertion R := fun v => Connectives.pure (φ v)
  refine ⟨?progress, ?result⟩
  · intro ts t hreach a ha
    obtain ⟨main, rest, hts, r, hr⟩ := reach_inv S w init hreach
    by_cases hv : ∃ v, L.toVal a = some v
    · exact Or.inl hv
    · have hn : L.toVal a = none := by
        cases hval : L.toVal a with
        | none => rfl
        | some v => exact (hv ⟨v, hval⟩).elim
      refine Or.inr ?_
      have hmem : a = main ∨ a ∈ rest := by
        have := ha
        rw [hts] at this
        exact List.mem_cons.mp this
      rcases hmem with hae | hrestmem
      · subst a
        exact wp_progress_open S w (MU := S.updates) (hMU := rfl)
          (E := ⊤) (e := main) (s := t) (Post := Qmain)
          (Frame := children w X rest) hr hn
      · obtain ⟨pre, post, hrest⟩ := exists_split_mem hrestmem
        subst rest
        let Frame : Assertion R :=
          X ⟨⊤, main, Qmain⟩ ∗ₙ (children w X pre ∗ₙ children w X post)
        have hEq :
            (S.pool ⊤ ∗ₙ w.state t ∗ₙ X ⟨⊤, main, Qmain⟩ ∗ₙ
              children w X (pre ++ a :: post)) =
            (S.pool ⊤ ∗ₙ w.state t ∗ₙ X ⟨⊤, a, w.forkPost⟩ ∗ₙ Frame) := by
          dsimp only [Frame]
          rw [children_split w X pre post a]
          ac_rfl
        have hrChild :
            (S.pool ⊤ ∗ₙ w.state t ∗ₙ X ⟨⊤, a, w.forkPost⟩ ∗ₙ Frame).holds r :=
          (BI.entails_of_eq hEq) r hr
        exact wp_progress_open S w (MU := S.updates) (hMU := rfl)
          (E := ⊤) (e := a) (s := t) (Post := w.forkPost)
          (Frame := Frame) hrChild hn
  · intro a ts t v hreach hv
    obtain ⟨main, rest, hts, r, hr⟩ := reach_inv S w init hreach
    simp only [List.cons.injEq] at hts
    obtain ⟨hamain, hrest⟩ := hts
    subst main
    subst rest
    have ha : L.ofVal v = a := L.of_to hv
    subst a
    have hXval : X ⟨⊤, L.ofVal v, Qmain⟩ ⊢ₙ
        shift ⊤ ⊤ (Connectives.pure (φ v)) := by
      refine Complete.trans ?_ (wp_value w ⊤ v Qmain).mp
      exact BI.entails_of_eq (wp_eq w ⊤ (L.ofVal v) Qmain).symm
    have hFrame : S.pool ⊤ ∗ₙ X ⟨⊤, L.ofVal v, Qmain⟩ ⊢ₙ
        S.pool ⊤ ∗ₙ shift ⊤ ⊤ (Connectives.pure (φ v)) :=
      BI.sep_mono Complete.refl hXval
    have hWand : S.pool ⊤ ∗ₙ shift ⊤ ⊤ (Connectives.pure (φ v)) ⊢ₙ
        BasicUpdate.upd (S.pool ⊤ ∗ₙ Connectives.pure (φ v)) := by
      change S.pool ⊤ ∗ₙ
        (S.pool ⊤ -∗ₙ BasicUpdate.upd (S.pool ⊤ ∗ₙ Connectives.pure (φ v))) ⊢ₙ _
      exact Complete.trans BI.sep_symm (BI.wand_elim Complete.refl)
    have hSmall : S.pool ⊤ ∗ₙ X ⟨⊤, L.ofVal v, Qmain⟩ ⊢ₙ
        BasicUpdate.upd (S.pool ⊤ ∗ₙ Connectives.pure (φ v)) :=
      Complete.trans hFrame hWand
    have hResEq :
        (S.pool ⊤ ∗ₙ w.state t ∗ₙ X ⟨⊤, L.ofVal v, Qmain⟩ ∗ₙ
          children w X ts) =
        ((S.pool ⊤ ∗ₙ X ⟨⊤, L.ofVal v, Qmain⟩) ∗ₙ
          (w.state t ∗ₙ children w X ts)) := by ac_rfl
    have hPoolX : (S.pool ⊤ ∗ₙ X ⟨⊤, L.ofVal v, Qmain⟩).holds r :=
      (BI.sep_left_affine
        (P := S.pool ⊤ ∗ₙ X ⟨⊤, L.ofVal v, Qmain⟩)
        (Q := w.state t ∗ₙ children w X ts)) r
        ((BI.entails_of_eq hResEq) r hr)
    have hUpd : (BasicUpdate.upd (S.pool ⊤ ∗ₙ Connectives.pure (φ v))).holds r :=
      hSmall r hPoolX
    obtain ⟨r', hr'⟩ := upd_holds hUpd
    have hp : ((Connectives.pure (φ v) : Assertion R)).holds r' :=
      (BI.sep_right_affine (P := S.pool ⊤)
        (Q := Connectives.pure (φ v))) r' hr'
    exact hp

/-- Maintain a resource split for each finite prefix of every schedule. -/
theorem adequacy {e : L.Expr} {s : L.State} {φ : L.Val → Prop}
    (init : Initial S w e s φ) : L.Safe e s φ := by
  exact adequacy_probe S w init

def TotalInitial (e : L.Expr) (s : L.State) (φ : L.Val → Prop) : Prop :=
  letI := S.updates
  ∃ r : Good R, (S.pool ⊤ ∗ₙ w.state s ∗ₙ
    twp w ⊤ e (fun v => Connectives.pure (φ v))).holds r

theorem forgetTotal {e : L.Expr} {s : L.State} {φ : L.Val → Prop}
    (init : TotalInitial S w e s φ) : Initial S w e s φ := by
  letI := S.updates
  obtain ⟨r,h⟩ := init
  exact ⟨r,BI.sep_right (BI.sep_right (twp_implies_wp w ⊤ e _)) r h⟩

/-- The termination case needs a decreasing multiset of thread derivations.
The partial-correctness case uses the existing finite-prefix simulation. -/
theorem total_adequacy {e : L.Expr} {s : L.State} {φ : L.Val → Prop}
    (init : TotalInitial S w e s φ) : L.Total e s φ where
  toSafe := adequacy S w (forgetTotal S w init)
  terminates := by sorry -- GAP A2

end Noel
