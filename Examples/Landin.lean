import Examples.Landin.Interface

/-! Landin's knot. A function body fetches its own code pointer from the
physical cell. The cell stores no WP and its invariant has no self reference. -/
namespace Noel.Shared.Landin
open Cell Iris.Std Iris.BI Noel.Carol Noel.Canon
open scoped Noel.Carol.Local

def ns : Namespace := nroot.@(20 : Nat)
variable [m : Model]

abbrev cell (f : Nat) : PropS := ∃ g, pt g ∗ ⌜g = f⌝
abbrev ref (f : Nat) : PropS := □ V.inv ns (cell f)
abbrev Desc (f g : Nat) : PropS := ⌜g = f⌝ ∗ ref f

theorem representable (f g : Nat) : Nonempty (V.Rep (Desc f g)) := ⟨inferInstance⟩

theorem install (f : Nat) : pt f ⊢ |={⊤}=> ref f := by
  have pack : pt f ⊢ ∃ g, pt g ∗ ⌜g = f⌝ := by
    iintro Hr
    iexists f
    iframe
    ipureintro
    rfl
  exact Complete.trans pack (S.share (Vault.store_valid User) ⊤ ns (cell f))

section
variable [p : Program] {f : Nat}

theorem readCell (f : Nat) (E : CoPset) :
    cell f ∗ emp ⊢
      WP Expr.load @ E { g => cell f ∗ ⌜g = f⌝ } := by
  change (∃ g, pt g ∗ ⌜g = f⌝) ∗ emp ⊢
    WP Expr.load @ E { v => (∃ g, pt g ∗ ⌜g = f⌝) ∗ ⌜v = f⌝ }
  iintro ⟨⟨%g,Hg,%hg⟩,_⟩
  wp_apply (read g) using [Hg] as v ⟨%hv,Hg⟩
  subst g
  subst v
  isplitr []
  · iexists f
    iframe
    ipureintro
    rfl
  ipureintro
  rfl

/-- Reclose the same row before any recursive use. -/
theorem fetch (f : Nat) : ref f ⊢ WP Expr.load { g => ⌜g = f⌝ } := by
  iintro #Hr
  iapply (S.atomicInv (world p.code) (Vault.store_valid User) CoPset.subseteq_top
    (cell f) loadAtomic emp (fun g => ⌜g = f⌝)
    (readCell f _))
  iframe #
  all_goals iempintro

/-- At a successor input, the next argument may even remain unchanged. -/
def rhs (next : Nat → Nat) : Nat → Expr
  | 0 => .ret 0
  | n + 1 => dispatch (next n)

theorem checkBody (next : Nat → Nat) (f : Nat) : uniform => ∀ x : Nat,
    (□ ∀ n, { ref f } (f n) { v => ⌜v = 0⌝ }) ∗ ref f ⊢
      WP (rhs next x) { v => ⌜v = 0⌝ } := by
  wp_library
  intro x
  iintro ⟨#IH,#Hr⟩
  cases x with
  | zero =>
    rw [rhs]
    wp_ret
    ipureintro
    rfl
  | succ n =>
    rw [rhs, dispatch]
    wp_apply (fetch f) using [] as g %hg
    subst g
    iapply IH
    iframe #

variable {next : Nat → Nat}

theorem call (code : ∀ n, p.code f n = some (rhs next n)) (n : Nat) :
    ref f ⊢ WP (f n) { v => ⌜v = 0⌝ } :=
  recursive_spec (world p.code) ⊤ (Expr.call f) (rhs next) (fun _ => ref f)
    (fun _ v => ⌜v = 0⌝) (fun j => entry (code j))
    (checkBody next f) n

/-- Only the closed entry theorem can realize a descriptor as a contract. -/
theorem realize (code : ∀ n, p.code f n = some (rhs next n)) (g : Nat) :
    Desc f g ⊢ ReturnsZero g := by
  iintro ⟨%hg,#Hr⟩
  subst g
  imodintro
  iintro %n _
  iapply (call code n)
  iframe #

theorem loadCallback (code : ∀ n, p.code f n = some (rhs next n)) :
    ref f ⊢ WP Expr.load { g => ReturnsZero g } := by
  iintro #Hr
  wp_apply (fetch f) using [] as g %hg
  iapply (realize code g)
  iunfold Desc
  iframe #
  ipureintro
  exact hg

def knot (f n : Nat) : Expr := .seq (.store f) fun _ => dispatch n

theorem run (code : ∀ n, p.code f n = some (rhs next n)) (s n : Nat) :
    pt s ⊢ WP (knot f n) { v => ⌜v = 0⌝ } := by
  unfold knot
  iintro Hs
  wp_apply (write s f) using [Hs] as v ⟨_,Hf⟩
  iapply fupd_wp
  imod (install f) $$ Hf with Hr
  imodintro
  iapply (applyLoaded n)
  iapply (loadCallback code)
  iexact Hr

theorem closed (code : ∀ n, p.code f n = some (rhs next n)) (s n : Nat) :
    (lang p.code).Safe (knot f n) s (fun v => v = 0) :=
  safe (wordView s) (initWord s) (run code s n)

end

def table (f : Nat) (next : Nat → Nat) : Code :=
  fun g n => if g = f then some (rhs next n) else none

omit m in
/-- Use `id` on the predecessor to count down. With `Nat.succ` a positive
argument repeats forever. Both satisfy the same partial contract. -/
theorem linked (f s n : Nat) (next : Nat → Nat) :
    (lang (table f next)).Safe (knot f n) s (fun v => v = 0) :=
  letI : Model := singleWord
  letI : Program := ⟨table f next⟩
  closed (f := f) (next := next) (fun j => by
    change table f next f j = _
    simp [table]) s n

end Noel.Shared.Landin
