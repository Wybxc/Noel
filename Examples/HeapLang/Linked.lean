import Examples.HeapLang.Landin
import Examples.HeapLang.Lock
import Examples.HeapLang.Once

/-! One machine, one layout and one code table for all four examples.
No client assumes an empty starting heap or distinct fresh addresses. -/
namespace Noel.HeapLang.Linked
open Ghost Jingle.BI Jingle.Std Carol
open scoped Carol.Local

/-- Labels 0, 1 and 2 implement recursive copy, the knot and acquisition.
The two mutually recursive slot entries carry the same pair of addresses. -/
def code (next : Nat → Nat) : Code
  | 0, c, x => some (Copy.implementation 0 c x)
  | 1, a, x => some (Landin.implementation next a x)
  | 2, a, _ => some (SpinLock.spin 2 a)
  | 3, .node [a,d], x => some (Once.body 3 a d (.job x))
  | 4, .node [a,d], x => some (Once.body 3 a d (.worker x))
  | _, _, _ => none

abbrev layout : Model where
  layout := bank HeapRole (Heap.Resource Nat Val) ⊕ᵍ bank Once.Store.Key (Saved Unit)

local instance : Model := layout

variable (next : Nat → Nat)

theorem enter (a d : Val) (i : Once.Request) :
    (lang (code next)).PureStep (Once.call 3 a d i) (Once.body 3 a d i) := by
  cases i <;> apply entry <;> rfl

theorem copy_safe (h : State) (t : Val) :
    (lang (code next)).Safe (.call (.closure 0 .unit) t) h (fun r => r = t) :=
  letI : Program := ⟨code next⟩
  safe h (Copy.run (tag := 0) (fun _ => rfl) t)

theorem knot_safe (h : State) (n : Nat) :
    (lang (code next)).Safe (Landin.knot 1 n) h (fun r => r = 0) :=
  letI : Program := ⟨code next⟩
  safe h (Landin.run (next := next) (tag := 1) (fun _ _ => rfl) n)

theorem lock_safe (h : State) (t : Val) :
    (lang (code next)).Safe (Lock.program 2 0 t) h (fun _ => True) :=
  letI : Program := ⟨code next⟩
  safe h (Lock.run (tag := 2) (copyTag := 0) t (fun _ => rfl) (fun _ => rfl))

theorem slot_safe (h : State) (x v : Val) :
    (lang (code next)).Safe (Once.program 3 x v) h (fun r => r = .unit ∨ r = .node [x]) :=
  letI : Program := ⟨code next⟩
  safe h (Once.run (tag := 3) (enter next) x v)

/-- There is no join between phases. The lock's child can still be active
when the parent allocates the knot or starts a separate race for the job. -/
def combined (t : Val) (n : Nat) (x : Val) : Expr :=
  .seq (Lock.program 2 0 t) fun _ =>
  .seq (Landin.knot 1 n) fun v =>
  .seq (Once.program 3 x v) fun result =>
  .call (.closure 0 .unit) result

theorem combined_spec (t : Val) (n : Nat) (x : Val) :
    closed (world (code next)) =>
      emp ⊢ WP (combined t n x) { r => ⌜r = .unit ∨ r = .node [x]⌝ } := by
  letI : Program := ⟨code next⟩
  wp_closed
  unfold combined
  iintro _
  wp_apply (Lock.run (tag := 2) (copyTag := 0) t (fun _ => rfl) (fun _ => rfl))
    using [] as u _
  wp_apply (Landin.run (next := next) (tag := 1) (fun _ _ => rfl) n) using [] as v %hv
  wp_apply (Once.run (tag := 3) (enter next) x v) using [] as result %hr
  wp_apply (Copy.run (tag := 0) (fun _ => rfl) result) using [] as r %eq
  ipureintro
  exact eq.symm ▸ hr

theorem combined_safe (h : State) (t : Val) (n : Nat) (x : Val) :
    (lang (code next)).Safe (combined t n x) h (fun r => r = .unit ∨ r = .node [x]) :=
  safe h (combined_spec next t n x)

end Noel.HeapLang.Linked
