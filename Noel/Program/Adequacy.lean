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

private theorem pure_imp_apply {p : Prop} {P Q : Assertion R} (hp : p)
    (h : P ⊢ₙ Connectives.pure p →ₙ Q) : P ⊢ₙ Q := by
  refine Complete.trans (BI.and_intro h (BI.pure_intro hp)) ?_
  exact BI.imp_elim Complete.refl

private theorem pure_imp_self_apply {p : Prop} {Q : Assertion R} (hp : p) :
    (Connectives.pure p →ₙ Q) ⊢ₙ Q :=
  pure_imp_apply hp Complete.refl

private theorem pure_true_imp_mp {P : Assertion R} :
    (Connectives.pure True →ₙ P) ⊢ₙ P := by
  have hEq : (Connectives.pure True : Assertion R) = emp := BI.pure_eq_emp trivial
  rw [hEq]
  have h := BI.imp_elim (P := Connectives.emp →ₙ P) (Q := emp) (T := P) Complete.refl
  exact Complete.trans (BI.and_intro Complete.refl (Affine.drop (P := Connectives.emp →ₙ P))) h

private theorem pure_true_imp_mpr {P : Assertion R} :
    P ⊢ₙ (Connectives.pure True →ₙ P) :=
  BI.pure_imp (fun _ => Complete.refl)

private theorem perm_splice {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂)
    (x y : α) (suffix : List α) {pre post : List α}
    (hl : l₁ = pre ++ x :: post) :
    ∃ pre' post', l₂ = pre' ++ x :: post' ∧
      ((pre ++ y :: post) ++ suffix).Perm ((pre' ++ y :: post') ++ suffix) := by
  induction h generalizing pre post with
  | nil =>
      exact ⟨pre, post, hl, List.Perm.refl _⟩
  | @cons a l₁ l₂ htail ih =>
      cases pre with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          exact ⟨[], l₂, rfl, (htail.cons y).append_right suffix⟩
      | cons c pre₀ =>
          simp only [List.cons_append, List.cons.injEq] at hl
          obtain ⟨rfl, hl'⟩ := hl
          obtain ⟨pre', post', hl₂, hperm⟩ := ih hl'
          refine ⟨a :: pre', post', by simp only [List.cons_append, hl₂], ?_⟩
          simpa only [List.append_assoc, List.cons_append] using hperm.cons a
  | @swap a b l =>
      cases pre with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          exact ⟨[a], l, rfl, (List.Perm.swap y a l).symm.append_right suffix⟩
      | cons c pre₀ =>
          simp only [List.cons_append, List.cons.injEq] at hl
          obtain ⟨rfl, hl'⟩ := hl
          cases pre₀ with
          | nil =>
              simp only [List.nil_append, List.cons.injEq] at hl'
              obtain ⟨rfl, rfl⟩ := hl'
              exact ⟨[], b :: l, rfl, (List.Perm.swap y b l).append_right suffix⟩
          | cons c' pre₁ =>
              simp only [List.cons_append, List.cons.injEq] at hl'
              obtain ⟨rfl, hl''⟩ := hl'
              refine ⟨a :: b :: pre₁, post, ?_, ?_⟩
              · simp [hl'']
              · have hs := (List.Perm.swap b a (pre₁ ++ y :: post)).symm.append_right suffix
                simpa only [List.append_assoc, List.cons_append] using hs
  | @trans l₁ l₂ l₃ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨pre₁, post₁, hl₂, hp₁⟩ := ih₁ hl
      obtain ⟨pre₂, post₂, hl₃, hp₂⟩ := ih₂ hl₂
      exact ⟨pre₂, post₂, hl₃, hp₁.trans hp₂⟩

private def PoolValues (L : Language) {A : Type} (ts : List (L.Expr × A)) : Prop :=
  ∀ t ∈ ts, (L.toVal t.1).isSome = true

private inductive PoolStepT (w : World L (Assertion R)) :
    List (L.Expr × (L.Val → Assertion R)) → L.State →
    List (L.Expr × (L.Val → Assertion R)) → L.State → Prop
  | schedule (pre post : List (L.Expr × (L.Val → Assertion R)))
      {e e' : L.Expr} {Q : L.Val → Assertion R}
      {s s' : L.State} {fs : List L.Expr} (h : L.step e s e' s' fs) :
      PoolStepT w (pre ++ (e, Q) :: post) s
        (((pre ++ (e', Q) :: post) ++ fs.map (fun c => (c, w.forkPost)))) s'

private def poolF (S : Store U R) (w : World L (Assertion R))
    (X : List (L.Expr × (L.Val → Assertion R)) → Assertion R) :
    List (L.Expr × (L.Val → Assertion R)) → Assertion R :=
  fun ts => all fun s => all fun ts' => all fun s' =>
    (Connectives.pure (PoolStepT w ts s ts' s') : Assertion R) →ₙ
      (w.state s -∗ₙ S.shift ⊤ ∅ (S.shift ∅ ⊤ (w.state s' ∗ₙ X ts')))

private def poolT (S : Store U R) (w : World L (Assertion R)) :
    List (L.Expr × (L.Val → Assertion R)) → Assertion R :=
  FP.least (poolF S w)

private theorem poolF_mono (S : Store U R) (w : World L (Assertion R)) :
    FP.Mono (poolF S w) := by
  letI : MaskedUpdate (Assertion R) := S.updates
  intro X Y h ts
  unfold poolF
  refine BI.all_mono fun s => ?_
  refine BI.all_mono fun ts' => ?_
  refine BI.all_mono fun s' => ?_
  refine BI.imp_right ?_
  refine BI.wand_right ?_
  refine MaskedUpdate.mono ?_
  refine MaskedUpdate.mono ?_
  exact BI.sep_right (h ts')

private theorem poolT_roll (S : Store U R) (w : World L (Assertion R))
    (ts : List (L.Expr × (L.Val → Assertion R))) :
    poolF S w (poolT S w) ts ⊢ₙ poolT S w ts :=
  FP.rollLeast (poolF_mono S w) ts

private theorem poolT_unfold (S : Store U R) (w : World L (Assertion R))
    (ts : List (L.Expr × (L.Val → Assertion R))) :
    poolT S w ts ⊢ₙ poolF S w (poolT S w) ts :=
  (FP.unfoldLeast (poolF_mono S w) ts).mp

private theorem poolF_of_no_step (S : Store U R) (w : World L (Assertion R))
    {X : List (L.Expr × (L.Val → Assertion R)) → Assertion R}
    {ts : List (L.Expr × (L.Val → Assertion R))}
    (hno : ∀ s ts' s', ¬ PoolStepT w ts s ts' s') :
    poolF S w X ts ⊣⊢ₙ emp := by
  constructor
  · exact Affine.drop
  · refine BI.all_intro fun s => BI.all_intro fun ts' => BI.all_intro fun s' => ?_
    exact BI.pure_imp fun hstep => False.elim (hno s ts' s' hstep)

private theorem no_pool_step_of_values (w : World L (Assertion R))
    {ts : List (L.Expr × (L.Val → Assertion R))} (hv : PoolValues L ts) :
    ∀ s ts' s', ¬ PoolStepT w ts s ts' s' := by
  intro s ts' s' hstep
  cases hstep with
  | @schedule pre post e e' Q s₀ s'₀ fs h =>
      have hmem : (e, Q) ∈ pre ++ (e, Q) :: post := by simp
      have hsome : (L.toVal e).isSome = true := hv _ hmem
      have hnone : L.toVal e = none := L.no_value_step h
      simp [hnone] at hsome

private theorem poolT_of_no_step (S : Store U R) (w : World L (Assertion R))
    {ts : List (L.Expr × (L.Val → Assertion R))}
    (hno : ∀ s ts' s', ¬ PoolStepT w ts s ts' s') :
    emp ⊢ₙ poolT S w ts := by
  have hF : emp ⊢ₙ poolF S w (poolT S w) ts :=
    (poolF_of_no_step S w (X := poolT S w) hno).mpr
  exact Complete.trans hF (poolT_roll S w ts)

private theorem poolT_of_values (S : Store U R) (w : World L (Assertion R))
    {ts : List (L.Expr × (L.Val → Assertion R))} (hv : PoolValues L ts) :
    emp ⊢ₙ poolT S w ts :=
  poolT_of_no_step S w (no_pool_step_of_values w hv)

private theorem poolT_nil (S : Store U R) (w : World L (Assertion R)) :
    emp ⊢ₙ poolT S w [] :=
  poolT_of_values S w (by intro t ht; simp at ht)

private theorem poolF_step (S : Store U R) (w : World L (Assertion R))
    {X : List (L.Expr × (L.Val → Assertion R)) → Assertion R}
    {ts : List (L.Expr × (L.Val → Assertion R))} (s : L.State)
    (ts' : List (L.Expr × (L.Val → Assertion R))) (s' : L.State) :
    poolF S w X ts ⊢ₙ
      (Connectives.pure (PoolStepT w ts s ts' s') →ₙ
        (w.state s -∗ₙ S.shift ⊤ ∅ (S.shift ∅ ⊤ (w.state s' ∗ₙ X ts')))) := by
  unfold poolF
  exact Complete.trans (BI.all_elim s)
    (Complete.trans (BI.all_elim ts') (BI.all_elim s'))

private theorem poolF_step_apply (S : Store U R) (w : World L (Assertion R))
    {X : List (L.Expr × (L.Val → Assertion R)) → Assertion R} {ts : List (L.Expr × (L.Val → Assertion R))}
    {s s' : L.State} {ts' : List (L.Expr × (L.Val → Assertion R))}
    (hstep : PoolStepT w ts s ts' s') :
    poolF S w X ts ⊢ₙ
      (w.state s -∗ₙ S.shift ⊤ ∅ (S.shift ∅ ⊤ (w.state s' ∗ₙ X ts'))) :=
  pure_imp_apply hstep (poolF_step S w s ts' s')

private theorem poolStepT_perm_source (w : World L (Assertion R))
    {ts₁ ts₂ : List (L.Expr × (L.Val → Assertion R))} (hperm : ts₁.Perm ts₂)
    {s ts' s'} (hstep : PoolStepT w ts₁ s ts' s') :
    ∃ ts'', PoolStepT w ts₂ s ts'' s' ∧ ts'.Perm ts'' := by
  cases hstep with
  | @schedule pre post e e' Q s₀ s'₀ fs h =>
      obtain ⟨pre', post', hts₂, hperm'⟩ :=
        perm_splice hperm (e, Q) (e', Q) (fs.map fun c => (c, w.forkPost)) rfl
      refine ⟨((pre' ++ (e', Q) :: post') ++ fs.map fun c => (c, w.forkPost)), ?_, hperm'⟩
      rw [hts₂]
      exact PoolStepT.schedule pre' post' h

private theorem poolT_perm (S : Store U R) (w : World L (Assertion R))
    {ts₁ ts₂ : List (L.Expr × (L.Val → Assertion R))} (hperm : ts₁.Perm ts₂) :
    poolT S w ts₁ ⊢ₙ poolT S w ts₂ := by
  letI : MaskedUpdate (Assertion R) := S.updates
  let Xperm : List (L.Expr × (L.Val → Assertion R)) → Assertion R :=
    fun ts => all fun ts' => Connectives.pure (ts.Perm ts') →ₙ poolT S w ts'
  have hclosed : FP.Below (poolF S w Xperm) Xperm := by
    intro ts
    refine BI.all_intro fun ts' => BI.pure_imp fun hp => ?_
    refine Complete.trans ?_ (poolT_roll S w ts')
    unfold poolF
    refine BI.all_intro fun s => ?_
    refine BI.all_intro fun ts'' => ?_
    refine BI.all_intro fun s'' => ?_
    refine BI.pure_imp fun hstep' => ?_
    refine BI.wand_intro ?_
    obtain ⟨ts''', hstep, hperm''⟩ := poolStepT_perm_source w hp.symm hstep'
    have hX : Xperm ts''' ⊢ₙ poolT S w ts'' := by
      refine pure_imp_apply hperm''.symm ?_
      exact BI.all_elim ts''
    refine Complete.trans (BI.wand_elim (poolF_step_apply S w hstep)) ?_
    refine MaskedUpdate.mono (MaskedUpdate.mono ?_)
    exact BI.sep_right hX
  have hInd : poolT S w ts₁ ⊢ₙ Xperm ts₁ :=
    FP.induct (F := poolF S w) (X := Xperm) hclosed ts₁
  have hAll : poolT S w ts₁ ⊢ₙ (Connectives.pure (ts₁.Perm ts₂) →ₙ poolT S w ts₂) :=
    Complete.trans hInd (BI.all_elim ts₂)
  exact pure_imp_apply hperm hAll

private theorem poolStepT_append_inv (w : World L (Assertion R))
    (r₁ r₂ : List (L.Expr × (L.Val → Assertion R)))
    {s ts' s'} (h : PoolStepT w (r₁ ++ r₂) s ts' s') :
    (∃ r₁', PoolStepT w r₁ s r₁' s' ∧ ts'.Perm (r₁' ++ r₂)) ∨
    (∃ r₂', PoolStepT w r₂ s r₂' s' ∧ ts'.Perm (r₁ ++ r₂')) := by
  generalize hsrc : (r₁ ++ r₂ : List (L.Expr × (L.Val → Assertion R))) = src at h
  cases h with
  | @schedule pre post e e' Q s₀ s'₀ fs hphys =>
      rcases List.append_eq_append_iff.mp hsrc with ⟨as, hpre, hr₂⟩ | ⟨bs, hr₁, hpost⟩
      · refine Or.inr ⟨((as ++ (e', Q) :: post) ++ fs.map fun c => (c, w.forkPost)), ?_, ?_⟩
        · rw [hr₂]
          exact PoolStepT.schedule as post hphys
        · rw [hpre]
          exact List.Perm.of_eq (by simp only [List.append_assoc])
      · cases bs with
        | nil =>
            have hr₂ : r₂ = (e, Q) :: post := by
              simpa only [List.nil_append] using hpost.symm
            refine Or.inr ⟨(((e', Q) :: post) ++ fs.map fun c => (c, w.forkPost)), ?_, ?_⟩
            · rw [hr₂]
              exact PoolStepT.schedule [] post hphys
            · rw [hr₁]
              exact List.Perm.of_eq (by simp only [List.append_assoc, List.nil_append])
        | cons x bs' =>
            simp only [List.cons_append, List.cons.injEq] at hpost
            obtain ⟨rfl, rfl⟩ := hpost
            refine Or.inl ⟨((pre ++ (e', Q) :: bs') ++ fs.map fun c => (c, w.forkPost)), ?_, ?_⟩
            · rw [hr₁]
              exact PoolStepT.schedule pre bs' hphys
            · have hcomm : (r₂ ++ fs.map fun c => (c, w.forkPost)).Perm
                  ((fs.map fun c => (c, w.forkPost)) ++ r₂) :=
                List.perm_append_comm
              have hleft := List.Perm.append_left (pre ++ (e', Q) :: bs') hcomm
              simpa only [List.append_assoc, List.cons_append] using hleft

private theorem poolT_strong_induct (S : Store U R) (w : World L (Assertion R))
    (Ψ : List (L.Expr × (L.Val → Assertion R)) → Assertion R)
    (h : FP.Below (poolF S w (fun ts => Ψ ts ∧ₙ poolT S w ts)) Ψ) :
    ∀ ts, poolT S w ts ⊢ₙ Ψ ts := by
  have hcl : FP.Below (poolF S w (fun ts => Ψ ts ∧ₙ poolT S w ts))
      (fun ts => Ψ ts ∧ₙ poolT S w ts) := by
    intro ts
    refine BI.and_intro (h ts) ?_
    refine Complete.trans ?_ (poolT_roll S w ts)
    exact poolF_mono S w (fun _ => BI.and_elim_r) ts
  intro ts
  exact Complete.trans
    (FP.induct (F := poolF S w) (X := fun ts => Ψ ts ∧ₙ poolT S w ts) hcl ts)
    BI.and_elim_l

private theorem poolT_append (S : Store U R) (w : World L (Assertion R))
    (l₁ l₂ : List (L.Expr × (L.Val → Assertion R))) :
    poolT S w l₁ ∗ₙ poolT S w l₂ ⊢ₙ poolT S w (l₁ ++ l₂) := by
  letI : MaskedUpdate (Assertion R) := S.updates
  let μ : List (L.Expr × (L.Val → Assertion R)) → Assertion R := poolT S w
  let Ψ1 : List (L.Expr × (L.Val → Assertion R)) → Assertion R :=
    fun l => all fun r => μ r -∗ₙ μ (l ++ r)
  let X1 : List (L.Expr × (L.Val → Assertion R)) → Assertion R :=
    fun l => Ψ1 l ∧ₙ μ l
  let P1 : List (L.Expr × (L.Val → Assertion R)) → Assertion R :=
    fun l => poolF S w X1 l
  let Ψ2 : List (L.Expr × (L.Val → Assertion R)) → Assertion R :=
    fun r => all fun l => P1 l -∗ₙ μ (l ++ r)
  let X2 : List (L.Expr × (L.Val → Assertion R)) → Assertion R :=
    fun r => Ψ2 r ∧ₙ μ r
  let P2 : List (L.Expr × (L.Val → Assertion R)) → Assertion R :=
    fun r => poolF S w X2 r
  have hP2μ : ∀ r, P2 r ⊢ₙ μ r := by
    intro r
    refine Complete.trans ?_ (poolT_roll S w r)
    exact poolF_mono S w (fun _ => BI.and_elim_r) r
  have hinner_closed : FP.Below P2 Ψ2 := by
    intro r
    refine BI.all_intro fun l => BI.wand_intro ?_
    refine Complete.trans ?_ (poolT_roll S w (l ++ r))
    unfold poolF
    refine BI.all_intro fun s => ?_
    refine BI.all_intro fun ts' => ?_
    refine BI.all_intro fun s' => ?_
    refine BI.pure_imp fun hstep => ?_
    refine BI.wand_intro ?_
    rcases poolStepT_append_inv w l r hstep with
      ⟨u1, hstep1, hperm1⟩ | ⟨u2, hstep2, hperm2⟩
    · have hP1step := poolF_step_apply S w (X := X1) hstep1
      have hMU : X1 u1 ∗ₙ μ r ⊢ₙ μ (u1 ++ r) := by
        have hwand : X1 u1 ⊢ₙ μ r -∗ₙ μ (u1 ++ r) :=
          Complete.trans BI.and_elim_l (BI.all_elim r)
        exact BI.wand_elim hwand
      have hPayload1 : X1 u1 ∗ₙ μ r ⊢ₙ μ ts' :=
        Complete.trans hMU (poolT_perm S w hperm1.symm)
      have hInner : (S.shift ∅ ⊤ (w.state s' ∗ₙ X1 u1)) ∗ₙ μ r ⊢ₙ
          S.shift ∅ ⊤ (w.state s' ∗ₙ μ ts') := by
        refine Complete.trans (MaskedUpdate.frame_right
          (E := ∅) (F := ⊤) (P := w.state s' ∗ₙ X1 u1) (R := μ r)) ?_
        refine MaskedUpdate.mono ?_
        refine Complete.trans
          (BI.entails_of_eq (BI.assoc (P := w.state s') (Q := X1 u1) (T := μ r))) ?_
        exact BI.sep_mono Complete.refl hPayload1
      refine Complete.trans
        (BI.sep_mono (BI.sep_mono (hP2μ r) Complete.refl) Complete.refl) ?_
      have hReorder : (μ r ∗ₙ P1 l) ∗ₙ w.state s ⊢ₙ
          (P1 l ∗ₙ w.state s) ∗ₙ μ r :=
        BI.entails_of_eq (by ac_rfl)
      refine Complete.trans hReorder ?_
      refine Complete.trans
        (BI.sep_mono (BI.wand_elim hP1step) Complete.refl) ?_
      refine Complete.trans (MaskedUpdate.frame_right
        (E := ⊤) (F := ∅)
        (P := S.shift ∅ ⊤ (w.state s' ∗ₙ X1 u1)) (R := μ r)) ?_
      exact MaskedUpdate.mono hInner
    · have hP2step := poolF_step_apply S w (X := X2) hstep2
      have hMU : X2 u2 ∗ₙ P1 l ⊢ₙ μ (l ++ u2) := by
        have hwand : X2 u2 ⊢ₙ P1 l -∗ₙ μ (l ++ u2) :=
          Complete.trans BI.and_elim_l (BI.all_elim l)
        exact BI.wand_elim hwand
      have hPayload2 : X2 u2 ∗ₙ P1 l ⊢ₙ μ ts' :=
        Complete.trans hMU (poolT_perm S w hperm2.symm)
      have hInner : (S.shift ∅ ⊤ (w.state s' ∗ₙ X2 u2)) ∗ₙ P1 l ⊢ₙ
          S.shift ∅ ⊤ (w.state s' ∗ₙ μ ts') := by
        refine Complete.trans (MaskedUpdate.frame_right
          (E := ∅) (F := ⊤) (P := w.state s' ∗ₙ X2 u2) (R := P1 l)) ?_
        refine MaskedUpdate.mono ?_
        refine Complete.trans
          (BI.entails_of_eq (BI.assoc (P := w.state s') (Q := X2 u2) (T := P1 l))) ?_
        exact BI.sep_mono Complete.refl hPayload2
      have hReorder : (P2 r ∗ₙ P1 l) ∗ₙ w.state s ⊢ₙ
          (P2 r ∗ₙ w.state s) ∗ₙ P1 l :=
        BI.entails_of_eq (by ac_rfl)
      refine Complete.trans hReorder ?_
      refine Complete.trans
        (BI.sep_mono (BI.wand_elim hP2step) Complete.refl) ?_
      refine Complete.trans (MaskedUpdate.frame_right
        (E := ⊤) (F := ∅)
        (P := S.shift ∅ ⊤ (w.state s' ∗ₙ X2 u2)) (R := P1 l)) ?_
      exact MaskedUpdate.mono hInner
  have hΨ2 : ∀ r, μ r ⊢ₙ Ψ2 r :=
    poolT_strong_induct S w Ψ2 hinner_closed
  have houter_closed : FP.Below P1 Ψ1 := by
    intro l
    refine BI.all_intro fun r => BI.wand_intro ?_
    have hwand : μ r ⊢ₙ P1 l -∗ₙ μ (l ++ r) :=
      Complete.trans (hΨ2 r) (BI.all_elim l)
    exact Complete.trans BI.sep_symm (BI.wand_elim hwand)
  have hΨ1 : ∀ l, μ l ⊢ₙ Ψ1 l :=
    poolT_strong_induct S w Ψ1 houter_closed
  exact BI.wand_elim (Complete.trans (hΨ1 l₁) (BI.all_elim l₂))

private def ThreadPoolAssertion (S : Store U R) (w : World L (Assertion R))
    (q : Query L (Assertion R)) : Assertion R :=
  poolT S w [(q.expr, q.post)]

private theorem children_Y_entails (S : Store U R) (w : World L (Assertion R))
    (Y : Family L (Assertion R))
    (hY : ∀ (e : L.Expr) (Q : L.Val → Assertion R),
      Y ⟨⊤, e, Q⟩ ⊢ₙ poolT S w [(e, Q)])
    (fs : List L.Expr) :
    children w Y fs ⊢ₙ children w (ThreadPoolAssertion S w) fs := by
  induction fs with
  | nil => exact Complete.refl
  | cons c cs ih =>
      change Y ⟨⊤, c, w.forkPost⟩ ∗ₙ children w Y cs ⊢ₙ
        ThreadPoolAssertion S w ⟨⊤, c, w.forkPost⟩ ∗ₙ
          children w (ThreadPoolAssertion S w) cs
      exact BI.sep_mono (hY c w.forkPost) ih

private theorem children_threadPool (S : Store U R) (w : World L (Assertion R))
    (fs : List L.Expr) :
    children w (ThreadPoolAssertion S w) fs ⊢ₙ
      poolT S w (fs.map fun c => (c, w.forkPost)) := by
  induction fs with
  | nil =>
      change emp ⊢ₙ poolT S w []
      exact poolT_nil S w
  | cons c cs ih =>
      change ThreadPoolAssertion S w ⟨⊤, c, w.forkPost⟩ ∗ₙ
          children w (ThreadPoolAssertion S w) cs ⊢ₙ
        poolT S w (((c, w.forkPost) :: cs.map fun c => (c, w.forkPost)))
      change poolT S w [(c, w.forkPost)] ∗ₙ
          children w (ThreadPoolAssertion S w) cs ⊢ₙ
        poolT S w ([(c, w.forkPost)] ++ cs.map fun c => (c, w.forkPost))
      refine Complete.trans (BI.sep_mono Complete.refl ih) ?_
      exact poolT_append S w [(c, w.forkPost)] (cs.map fun c => (c, w.forkPost))

private theorem poolStep_singleton_inv (w : World L (Assertion R))
    {e : L.Expr} {Q : L.Val → Assertion R} {s ts' s'}
    (h : PoolStepT w [(e, Q)] s ts' s') :
    ∃ e' fs, L.step e s e' s' fs ∧
      ts' = (e', Q) :: fs.map fun c => (c, w.forkPost) := by
  generalize hsrc : ([(e, Q)] : List (L.Expr × (L.Val → Assertion R))) = src at h
  cases h with
  | @schedule pre post e0 e' Q0 s₀ s'₀ fs hphys =>
      cases pre with
      | cons x xs => simp at hsrc
      | nil =>
          simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq, List.nil_eq] at hsrc
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsrc
          exact ⟨e', fs, hphys, rfl⟩

private theorem twp_to_poolT (S : Store U R) (w : World L (Assertion R))
    [MU : MaskedUpdate (Assertion R)] (hMU : MU = S.updates)
    (e : L.Expr) (Q : L.Val → Assertion R) :
    twp w ⊤ e Q ⊢ₙ poolT S w [(e, Q)] := by
  subst MU
  letI : MaskedUpdate (Assertion R) := S.updates
  let Y : Family L (Assertion R) := fun q =>
    Connectives.pure (q.mask = ⊤) →ₙ poolT S w [(q.expr, q.post)]
  have hYtop : ∀ (e : L.Expr) (Q : L.Val → Assertion R),
      Y ⟨⊤, e, Q⟩ ⊢ₙ poolT S w [(e, Q)] := by
    intro e Q
    exact pure_imp_apply rfl Complete.refl
  have hclosed : FP.Below (stepWP w Y) Y := by
    intro q
    rcases q with ⟨E, e, Q⟩
    unfold Y
    dsimp only
    refine BI.pure_imp fun hE => ?_
    change E = ⊤ at hE
    subst E
    cases hv : L.toVal e with
    | some v =>
        have hval : PoolValues L [(e, Q)] := by
          intro t ht
          simp only [List.mem_singleton] at ht
          subst t
          simp [hv]
        have hP := poolT_of_values S w hval
        simp only [stepWP, hv]
        change S.shift ⊤ ⊤ (Q v) ⊢ₙ poolT S w [(e, Q)]
        exact Complete.trans Affine.drop hP
    | none =>
        rw [stepWP_eq w Y ⟨⊤, e, Q⟩]
        simp only [hv]
        refine Complete.trans ?_ (poolT_roll S w [(e, Q)])
        unfold poolF
        refine BI.all_intro fun s => ?_
        refine BI.all_intro fun ts' => ?_
        refine BI.all_intro fun s' => ?_
        refine BI.pure_imp fun hstep => ?_
        refine BI.wand_intro ?_
        obtain ⟨e', fs, hphys, hts'⟩ := poolStep_singleton_inv w hstep
        have hChildren : children w Y fs ⊢ₙ
            poolT S w (fs.map fun c => (c, w.forkPost)) :=
          Complete.trans (children_Y_entails S w Y hYtop fs)
            (children_threadPool S w fs)
        have hPayloadBase : Y ⟨⊤, e', Q⟩ ∗ₙ children w Y fs ⊢ₙ
            poolT S w ((e', Q) :: fs.map fun c => (c, w.forkPost)) := by
          refine Complete.trans (BI.sep_mono (hYtop e' Q) hChildren) ?_
          exact poolT_append S w [(e', Q)] (fs.map fun c => (c, w.forkPost))
        have hPayload : w.state s' ∗ₙ Y ⟨⊤, e', Q⟩ ∗ₙ children w Y fs ⊢ₙ
            w.state s' ∗ₙ poolT S w ts' := by
          have h1 := BI.sep_mono (P := w.state s') Complete.refl hPayloadBase
          simpa [hts'] using h1
        refine Complete.trans (BI.wand_elim (BI.all_elim s)) ?_
        refine MaskedUpdate.mono ?_
        refine Complete.trans
            (BI.and_elim_r (P := Connectives.pure (L.Reducible e s))
              (Q := all fun e₂ => all fun s₂ => all fun fs₂ =>
                Connectives.pure (L.step e s e₂ s₂ fs₂) →ₙ
                  S.shift ∅ ⊤ (w.state s₂ ∗ₙ Y ⟨⊤, e₂, Q⟩ ∗ₙ children w Y fs₂))) ?_
        refine Complete.trans
            (BI.all_elim e' (F := fun e₂ => all fun s₂ => all fun fs₂ =>
              Connectives.pure (L.step e s e₂ s₂ fs₂) →ₙ
                S.shift ∅ ⊤ (w.state s₂ ∗ₙ Y ⟨⊤, e₂, Q⟩ ∗ₙ children w Y fs₂))) ?_
        refine Complete.trans
            (BI.all_elim s' (F := fun s₂ => all fun fs₂ =>
              Connectives.pure (L.step e s e' s₂ fs₂) →ₙ
                S.shift ∅ ⊤ (w.state s₂ ∗ₙ Y ⟨⊤, e', Q⟩ ∗ₙ children w Y fs₂))) ?_
        refine Complete.trans
            (BI.all_elim fs (F := fun fs₂ =>
              Connectives.pure (L.step e s e' s' fs₂) →ₙ
                S.shift ∅ ⊤ (w.state s' ∗ₙ Y ⟨⊤, e', Q⟩ ∗ₙ children w Y fs₂))) ?_
        refine Complete.trans (pure_imp_self_apply hphys) ?_
        exact MaskedUpdate.mono hPayload
  rw [twp_eq w ⊤ e Q]
  exact Complete.trans
    (FP.induct (F := stepWP w) (X := Y) hclosed ⟨⊤, e, Q⟩) (hYtop e Q)

private theorem map_fst_split {pre post : List L.Expr} {e : L.Expr}
    {ts : List (L.Expr × (L.Val → Assertion R))}
    (h : ts.map Prod.fst = pre ++ e :: post) :
    ∃ preT Q postT,
      ts = preT ++ (e, Q) :: postT ∧
      preT.map Prod.fst = pre ∧
      postT.map Prod.fst = post := by
  induction pre generalizing ts with
  | nil =>
      cases ts with
      | nil => simp at h
      | cons t rest =>
          obtain ⟨a, Q⟩ := t
          simp only [List.map_cons, List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, hrest⟩ := h
          exact ⟨[], Q, rest, rfl, rfl, hrest⟩
  | cons x pre ih =>
      cases ts with
      | nil => simp at h
      | cons t rest =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
          obtain ⟨ht, hrest⟩ := h
          obtain ⟨preT, Q, postT, hts, hpre, hpost⟩ := ih hrest
          refine ⟨t :: preT, Q, postT, ?_, ?_, hpost⟩
          · simp only [List.cons_append, hts]
          · simp only [List.map_cons, ht, hpre]

private theorem poolStep_lift (w : World L (Assertion R))
    {ts : List (L.Expr × (L.Val → Assertion R))} {s es' s'}
    (h : L.PoolStep (ts.map Prod.fst) s es' s') :
    ∃ ts', PoolStepT w ts s ts' s' ∧ ts'.map Prod.fst = es' := by
  generalize hsrc : ts.map Prod.fst = src at h
  cases h with
  | @schedule e₀ s₀ e₁ s₁ fs pre post hphys =>
      obtain ⟨preT, Q, postT, hts, hpre, hpost⟩ := map_fst_split hsrc
      let ts' : List (L.Expr × (L.Val → Assertion R)) :=
        (preT ++ (e₁, Q) :: postT) ++ fs.map fun c => (c, w.forkPost)
      refine ⟨ts', ?_, ?_⟩
      · rw [hts]
        exact PoolStepT.schedule preT postT hphys
      · simp [ts', hpre, hpost, List.append_assoc, Function.comp_def]

private def accCandidate (S : Store U R) (w : World L (Assertion R))
    (ts : List (L.Expr × (L.Val → Assertion R))) : Assertion R :=
  all fun s => S.pool ⊤ ∗ₙ w.state s -∗ₙ
    Connectives.pure (Acc L.Descends (ts.map Prod.fst, s))

private theorem poolAcc_closed (S : Store U R) (w : World L (Assertion R))
    (ts : List (L.Expr × (L.Val → Assertion R))) :
    poolF S w (accCandidate S w) ts ⊢ₙ accCandidate S w ts := by
  letI : MaskedUpdate (Assertion R) := S.updates
  let P := accCandidate S w
  refine BI.all_intro fun s => BI.wand_intro ?_
  intro r hr
  refine Acc.intro (ts.map Prod.fst, s) ?_
  intro next hnext
  rcases next with ⟨es', s'⟩
  have hstepPhys : L.PoolStep (ts.map Prod.fst) s es' s' := hnext
  obtain ⟨ts', hstep, hmap⟩ := poolStep_lift w hstepPhys
  let R : Assertion R := w.state s' ∗ₙ P ts'
  have hUpd : (poolF S w P ts ∗ₙ (S.pool ⊤ ∗ₙ w.state s)) ⊢ₙ
      BasicUpdate.upd (S.pool ⊤ ∗ₙ R) := by
    have hWand : poolF S w P ts ∗ₙ w.state s ⊢ₙ
        S.shift ⊤ ∅ (S.shift ∅ ⊤ R) :=
      BI.wand_elim (poolF_step_apply S w (X := P) hstep)
    have hWand2 : w.state s ∗ₙ poolF S w P ts ⊢ₙ
        S.shift ⊤ ∅ (S.shift ∅ ⊤ R) :=
      Complete.trans BI.sep_symm hWand
    have hTrans : w.state s ∗ₙ poolF S w P ts ⊢ₙ S.shift ⊤ ⊤ R :=
      Complete.trans hWand2
        (MaskedUpdate.trans (E := ⊤) (F := ∅) (G := ⊤) (P := R))
    have hWandUpd : w.state s ∗ₙ poolF S w P ts ⊢ₙ
        (S.pool ⊤ -∗ₙ BasicUpdate.upd (S.pool ⊤ ∗ₙ R)) :=
      Complete.trans hTrans (BI.entails_of_eq (S.shift_eq ⊤ ⊤ R))
    have hUE : (w.state s ∗ₙ poolF S w P ts) ∗ₙ S.pool ⊤ ⊢ₙ
        BasicUpdate.upd (S.pool ⊤ ∗ₙ R) := BI.wand_elim hWandUpd
    have hReorder : (poolF S w P ts ∗ₙ (S.pool ⊤ ∗ₙ w.state s)) ⊢ₙ
        ((w.state s ∗ₙ poolF S w P ts) ∗ₙ S.pool ⊤) :=
      BI.entails_of_eq (by ac_rfl)
    refine Complete.trans hReorder ?_
    exact hUE
  have hUpdR : (BasicUpdate.upd (S.pool ⊤ ∗ₙ R)).holds r := hUpd r hr
  obtain ⟨t, ht⟩ := upd_holds hUpdR
  have hAccEnt : (S.pool ⊤ ∗ₙ R) ⊢ₙ
      Connectives.pure (Acc L.Descends (ts'.map Prod.fst, s')) := by
    have hP : P ts' ⊢ₙ
        (S.pool ⊤ ∗ₙ w.state s' -∗ₙ
          Connectives.pure (Acc L.Descends (ts'.map Prod.fst, s'))) :=
      BI.all_elim s'
    have hW : P ts' ∗ₙ (S.pool ⊤ ∗ₙ w.state s') ⊢ₙ
        Connectives.pure (Acc L.Descends (ts'.map Prod.fst, s')) :=
      BI.wand_elim hP
    have hReorder : (S.pool ⊤ ∗ₙ R) ⊢ₙ
        (P ts' ∗ₙ (S.pool ⊤ ∗ₙ w.state s')) :=
      by
        change (S.pool ⊤ ∗ₙ (w.state s' ∗ₙ P ts')) ⊢ₙ
          (P ts' ∗ₙ (S.pool ⊤ ∗ₙ w.state s'))
        exact BI.entails_of_eq (by ac_rfl)
    exact Complete.trans hReorder hW
  have hAcc : Acc L.Descends (ts'.map Prod.fst, s') := hAccEnt t ht
  simpa [hmap] using hAcc

private theorem poolT_to_acc (S : Store U R) (w : World L (Assertion R))
    (ts : List (L.Expr × (L.Val → Assertion R))) (s : L.State) :
    poolT S w ts ⊢ₙ
      (S.pool ⊤ ∗ₙ w.state s -∗ₙ
        Connectives.pure (Acc L.Descends (ts.map Prod.fst, s))) := by
  have h := FP.induct (F := poolF S w) (X := accCandidate S w)
    (poolAcc_closed S w) ts
  exact Complete.trans h (BI.all_elim s)

/-- The least fixed point on pools yields accessibility for every scheduler choice.
The finite-prefix simulation supplies safety and the main result. -/
theorem total_adequacy {e : L.Expr} {s : L.State} {φ : L.Val → Prop}
    (init : TotalInitial S w e s φ) : L.Total e s φ where
  toSafe := adequacy S w (forgetTotal S w init)
  terminates := by
    letI : MaskedUpdate (Assertion R) := S.updates
    let Qmain : L.Val → Assertion R := fun v => Connectives.pure (φ v)
    obtain ⟨r, hr⟩ := init
    have hTwp : twp w ⊤ e Qmain ⊢ₙ poolT S w [(e, Qmain)] :=
      twp_to_poolT S w (MU := S.updates) rfl e Qmain
    have hRes2 : (S.pool ⊤ ∗ₙ (w.state s ∗ₙ poolT S w [(e, Qmain)])).holds r :=
      (BI.sep_mono Complete.refl (BI.sep_mono Complete.refl hTwp)) r hr
    have hReorder : (S.pool ⊤ ∗ₙ (w.state s ∗ₙ poolT S w [(e, Qmain)])) ⊢ₙ
        (poolT S w [(e, Qmain)] ∗ₙ (S.pool ⊤ ∗ₙ w.state s)) :=
      BI.entails_of_eq (by ac_rfl)
    have hRes3 : (poolT S w [(e, Qmain)] ∗ₙ (S.pool ⊤ ∗ₙ w.state s)).holds r :=
      hReorder r hRes2
    have hAcc := (BI.wand_elim (poolT_to_acc S w [(e, Qmain)] s)) r hRes3
    have hp : ((Connectives.pure (Acc L.Descends ([e], s)) : Assertion R)).holds r := by
      simpa using hAcc
    exact hp

end Noel
