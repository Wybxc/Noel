import Examples.Landin.Interface

/-! Landin's knot. A function body fetches its own code pointer from the
physical cell. The cell stores no WP and its invariant has no self reference. -/
namespace Noel.Shared.Landin
open Cell Iris.Std Iris.BI Noel.Carol Noel.Canon
open scoped Noel.Carol.Local

def ns : Namespace := nroot.@(20 : Nat)
variable [m : Model]

abbrev cell (f : Nat) : PropS := ∃ g, pt g ∗ ⌜g = f⌝
abbrev ref (f : Nat) : PropS := inv ns (cell f)
abbrev loaded (f g : Nat) : PropS := ⌜g = f⌝ ∗ ref f

theorem representable (f g : Nat) : Storable (loaded f g) (loaded f g) := inferInstance

theorem install (f : Nat) : pt f ⊢ |={⊤}=> ref f := by
  have pack : pt f ⊢ ∃ g, pt g ∗ ⌜g = f⌝ := by
    iintro Hr
    iexists f
    iframe
    ipureintro
    rfl
  exact Complete.trans pack (inv_alloc ⊤ ns (cell f))

section
variable [p : Program] {f : Nat}

/-- Restore the same row before any recursive use. -/
theorem fetch (f : Nat) :
    closed (world p.code) => ref f ⊢ TWP Expr.load { g => ⌜g = f⌝ } := by
  wp_library
  iintro #Hr
  iinv Hr with ⟨%g,Hg,%hg⟩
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

/-- At a successor input, the next argument may even remain unchanged. -/
def rhs (next : Nat → Nat) : Nat → Expr
  | 0 => .ret 0
  | n + 1 => dispatch (next n)

section
variable (next : Nat → Nat) (f : Nat)

theorem checkBody :
    library (world p.code) => ∀ (x : Nat),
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
end

variable {next : Nat → Nat}

theorem call (code : ∀ n, p.code f n = some (rhs next n)) (n : Nat) :
    closed (world p.code) => ref f ⊢ WP (f n) { v => ⌜v = 0⌝ } :=
  recursive_spec (world p.code) ⊤ (Expr.call f) (rhs next) (fun _ => ref f)
    (fun _ v => ⌜v = 0⌝) (fun j => entry (code j))
    (checkBody next f) n

/-- Only the closed entry theorem can realize a descriptor as a contract. -/
theorem realize (code : ∀ n, p.code f n = some (rhs next n)) (g : Nat) :
    closed (world p.code) => loaded f g ⊢ ReturnsZero g := by
  wp_library
  iintro ⟨%hg,#Hr⟩
  subst g
  imodintro
  iintro %n _
  iapply (call code n)
  iframe #

theorem loadCallback (code : ∀ n, p.code f n = some (rhs next n)) :
    closed (world p.code) => ref f ⊢ WP Expr.load { g => ReturnsZero g } := by
  wp_library
  iintro #Hr
  wp_apply (fetch f) using [] as g %hg
  iapply (realize code g)
  iunfold loaded
  iframe #
  ipureintro
  exact hg

def knot (f n : Nat) : Expr := .seq (.store f) fun _ => dispatch n

theorem run (code : ∀ n, p.code f n = some (rhs next n)) (s n : Nat) :
    closed (world p.code) => pt s ⊢ WP (knot f n) { v => ⌜v = 0⌝ } := by
  wp_library
  unfold knot
  iintro Hs
  wp_apply (write s f) using [Hs] as v ⟨_,Hf⟩
  imod (install f) $$ Hf with Hr
  iapply (applyLoaded n)
  iapply (loadCallback code)
  iexact Hr

theorem safety (code : ∀ n, p.code f n = some (rhs next n)) (s n : Nat) :
    (lang p.code).Safe (knot f n) s (fun v => v = 0) :=
  safeWord (run code s n)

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
  safety (f := f) (next := next) (fun j => by
    change table f next f j = _
    simp [table]) s n

end Noel.Shared.Landin
