import Examples.HeapLang.Once.Client
import Examples.HeapLang.Once.Store

/-! Both the shared slot and the private data are allocated at run time.
Only the closure that wins the race has permission to read the data. -/
namespace Noel.HeapLang.Once
open Store Ghost Jingle.BI Jingle.Std Carol
open scoped Carol.Local

def race (tag : Nat) (a d x : Val) : Expr :=
  .seq (.fork (call tag a d (.worker x))) fun _ => call tag a d (.worker x)

def program (tag : Nat) (x v : Val) : Expr :=
  .seq (.alloc .unit) fun a =>
  .seq (.alloc v) fun d =>
  .seq (.store a (target tag a d)) fun _ => race tag a d x

variable [m : Model] [InG resources Key (Saved Unit)]

/-- If both consumers returned a success receipt, the same full data cell
would have to be owned twice. This is a resource theorem about two outcomes. -/
theorem atMostOne (ρ : Code) (k : Name Key) (d v : Val) (Φ Ψ : Val → PropH) (r s : Val) :
    □ saved k (d ↦ v) ∗ outcome (slot ρ) k Φ r ∗ outcome (slot ρ) k Ψ s ⊢
      ⌜r = .unit ∨ s = .unit⌝ := by
  iintro ⟨#Hname,Hr,Hs⟩
  icases winner (slot ρ) k (d ↦ v) Φ r $$ [$Hname $Hr] with (%hr | ⟨%x,_,_,Ha⟩)
  · ipureintro
    exact Or.inl hr
  icases winner (slot ρ) k (d ↦ v) Ψ s $$ [$Hname $Hs] with (%hs | ⟨%y,_,_,Hb⟩)
  · ipureintro
    exact Or.inr hs
  ihave %no := pointsTo_distinct d d v v $$ [$Ha $Hb]
  exact (no rfl).elim

variable [p : Program] {tag : Nat}

omit [InG resources Key (Saved Unit)] in
theorem readData (d v : Val) :
    closed (world p.code) => d ↦ v ⊢ WP (Expr.load d) { d ↦ v } := by
  wp_closed
  iintro H
  wp_load H
  iexact H

variable (steps : ∀ a d i, (lang p.code).PureStep (call tag a d i) (body tag a d i))
include steps

theorem child (k : Name Key) (a d x v : Val) :
    closed (world p.code) =>
      handle (slot p.code) k tag a d (d ↦ v) ⊢ WP (call tag a d (.worker x)) { emp } := by
  wp_closed
  iintro ⟨#Hs,#Hk⟩
  wp_apply (worker (slot p.code) k tag a d (d ↦ v) (readData d v) (steps a d) x)
    using [] as r _
  iempintro

theorem parallel (k : Name Key) (a d x v : Val) :
    closed (world p.code) => handle (slot p.code) k tag a d (d ↦ v) ⊢
      WP (race tag a d x) { r => outcome (slot p.code) k (echo x) r } := by
  wp_closed
  unfold race
  iintro ⟨#Hs,#Hk⟩
  ihave Hchild := child steps k a d x v $$ []
  · iunfold handle
    iframe #
  wp_fork Hchild
  wp_apply (worker (slot p.code) k tag a d (d ↦ v) (readData d v) (steps a d) x)
    using [] as r H
  iexact H

theorem run (x v : Val) :
    closed (world p.code) => emp ⊢
      WP (program tag x v) { r => ⌜r = .unit ∨ r = .node [x]⌝ } := by
  wp_closed
  unfold program
  iintro _
  wp_alloc a as Ha
  wp_alloc d as Hd
  wp_store Ha
  imod (saved_alloc Key (d ↦ v)) $$ [] with ⟨%k,Hk⟩
  · iempintro
  have ne : target tag a d ≠ .unit := by intro h; cases h
  imod (Store.install k a (target tag a d) ne (d ↦ v)) $$ [Ha Hk Hd] with ⟨#Hs,#Hk⟩
  · iframe
  wp_apply (parallel steps k a d x v) using [] as r Hr
  icases winner (slot p.code) k (d ↦ v) (echo x) r $$ [$Hk $Hr] with (%hr | ⟨%y,%hr,%hy,_⟩)
  · ipureintro
    exact Or.inl hr
  · ipureintro
    subst y
    exact Or.inr hr

end Noel.HeapLang.Once
