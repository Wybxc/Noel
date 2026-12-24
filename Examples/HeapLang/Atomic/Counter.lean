import Examples.HeapLang.Atomic.Interface
import Noel.HeapLang.Tactics

/-! Two increments race on a fresh counter. A second, ghost-only finite
map has one key per worker. Its entries count the successful commits.
Only the operation's logically atomic specification is used here. -/
namespace Noel.HeapLang.Counter
open Ghost Jingle.BI Jingle.Std Carol
open scoped Carol.Local

inductive Contribution
def ns : Namespace := nroot.@(30 : Nat)

abbrev ledger (x y : Nat) : Heap.Map Bool Nat :=
  (Heap.Map.empty.set false (some x)).set true (some y)

variable [m : Model] [InG resources Contribution (Heap.Resource Bool Nat)]
variable (γ : Name Contribution)

abbrev ticket (i : Bool) : PropH := Heap.pointsTo γ i 1 (0 : Nat)
abbrev receipt (i : Bool) : PropH := Heap.pointsTo γ i 1 (1 : Nat)

abbrev contributions (n : Nat) : PropH :=
  ∃ x y : Nat, ⌜x ≤ 1 ∧ y ≤ 1 ∧ n = x + y⌝ ∗ Heap.interp γ (ledger x y)

theorem allocate :
    (emp : PropH) ⊢ |={⊤}=> ∃ g, contributions g 0 ∗ ticket g true ∗ ticket g false := by
  let h : Heap.Map Bool Nat := .empty
  iintro _
  imod (own_alloc resources Contribution (Heap.authority h) (Heap.authority_valid h))
    $$ [] with ⟨%g,Hg⟩
  · iempintro
  imod (Heap.alloc g (h := h) (l := false) rfl 0) $$ Hg with ⟨Hg,Hf⟩
  imod (Heap.alloc g (h := h.set false (some 0)) (l := true) rfl 0) $$ Hg with ⟨Hg,Ht⟩
  imodintro
  iexists g
  isplitl [Hg]
  · iexists 0, 0
    isplitr [Hg]
    · ipureintro
      decide
    iexact Hg
  iframe

theorem spend (i : Bool) (h : Heap.Map Bool Nat) (E : CoPset) :
    Heap.interp γ h ∗ ticket γ i ⊢ |={E}=> ⌜h.lookup i = some 0⌝ ∗
      Heap.interp γ (h.set i (some 1)) ∗ receipt γ i := by
  intro r hr
  have zero : h.lookup i = some 0 := Heap.lookup (s := resources) γ h i 1 0 r hr
  have step := Heap.store (s := resources) γ zero 1
  exact Complete.trans step (Complete.trans basic_to_shift (MaskedUpdate.mono
    (Complete.trans Noel.BI.emp_sep.mpr (Noel.BI.sep_mono_left (Noel.BI.pure_intro zero))))) r hr

theorem mark (i : Bool) (n : Nat) (E : CoPset) :
    contributions γ n ∗ ticket γ i ⊢ |={E}=>
      ⌜1 ≤ n+1 ∧ n+1 ≤ 2⌝ ∗ contributions γ (n+1) ∗ receipt γ i := by
  iintro ⟨⟨%x,%y,%bound,Hg⟩,Ht⟩
  imod (spend γ i (ledger x y) E) $$ [Hg Ht] with ⟨%empty,Hg,Hr⟩
  · iframe
  imodintro
  cases i
  · have hx : x = 0 := Option.some.inj empty
    have write : (ledger x y).set false (some 1) = ledger 1 y := by
      ext i
      cases i <;> rfl
    isimp only [write] at Hg
    iframe
    isplitr [Hg]
    · ipureintro
      omega
    iexists 1, y
    iframe
    ipureintro
    omega
  · have hy : y = 0 := Option.some.inj empty
    have write : (ledger x y).set true (some 1) = ledger x 1 := by
      ext i
      cases i <;> rfl
    isimp only [write] at Hg
    iframe
    isplitr [Hg]
    · ipureintro
      omega
    iexists x, 1
    iframe
    ipureintro
    omega

variable [p : Program] (b : Counter p.code) (a : Val)

abbrev row : PropH := Atomic.sharedState (b.value a) id (contributions γ)
abbrev shared : PropH := inv ns (row γ b a)
abbrev result (v : Val) : Prop := ∃ n : Nat, v = .nat n ∧ 1 ≤ n ∧ n ≤ 2
abbrev done (i : Bool) (v : Val) : PropH := ⌜result v⌝ ∗ receipt γ i

theorem make : a ↦ 0 ∗ contributions γ 0 ⊢ |={⊤}=> shared γ b a := by
  letI := b.store
  apply inv_alloc_from
  iintro ⟨Ha,Hg⟩
  iexists 0
  isimp only [id]
  iframe
  iapply (b.init a)
  iexact Ha

theorem worker (i : Bool) :
    closed (world p.code) => shared γ b a ∗ ticket γ i ⊢ WP (b.inc a) { r => done γ i r } := by
  wp_closed
  apply Atomic.Triple.invariant (b.increment a ∅) CoPset.subseteq_top LawfulSet.empty_subset
    id (contributions γ)
  intro n _
  iintro ⟨Ha,Hg,Ht⟩
  imod (mark γ i n _) $$ [Hg Ht] with ⟨%h,Hg,Hr⟩
  · iframe
  imodintro
  isplitl [Ha Hg]
  · iexists (n+1)
    isimp only [id] at Ha
    isimp only [id]
    iframe
  iunfold done
  iframe
  ipureintro
  exact ⟨_,rfl,h⟩

def race (inc : Val → Expr) (l : Val) : Expr := .seq (.fork (inc l)) fun _ => inc l
def program (inc : Val → Expr) : Expr := .seq (.alloc 0) (race inc)

theorem child :
    closed (world p.code) => shared γ b a ∗ ticket γ true ⊢ WP (b.inc a) { emp } := by
  wp_closed
  iintro ⟨#Hi,Ht⟩
  wp_apply (worker γ b a true) using [Ht] as v _
  iempintro

theorem parallel :
    closed (world p.code) => shared γ b a ∗ ticket γ true ∗ ticket γ false ⊢
      WP (race b.inc a) { r => ⌜result r⌝ } := by
  wp_closed
  unfold race
  iintro ⟨#Hi,Ht,Hf⟩
  ihave Hchild := child γ b a $$ [$Hi $Ht]
  wp_fork Hchild
  wp_apply (worker γ b a false) using [Hf] as v ⟨%h,_⟩
  ipureintro
  exact h

theorem run :
    closed (world p.code) => emp ⊢ WP (program b.inc) { r => ⌜result r⌝ } := by
  wp_closed
  unfold program
  iintro _
  wp_alloc l as Hl
  imod allocate $$ [] with ⟨%g,Hg,Ht,Hf⟩
  · iempintro
  imod (make g b l) $$ [Hl Hg] with Hi
  · iframe
  iapply (parallel g b l)
  iframe

end Noel.HeapLang.Counter
