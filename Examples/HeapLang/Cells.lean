import Noel.HeapLang

/-! Dynamic allocation, framing and parallel readers on the same machine. -/
namespace Noel.HeapLang.Cells
open Jingle.BI Jingle.Std Carol
open scoped Carol.Local

/-- Overwrite the first cell, read the second and release both. -/
def two (v w : Val) : Expr :=
  .seq (.alloc v) fun a =>
  .seq (.alloc w) fun b =>
  .seq (.store a .unit) fun _ =>
  .seq (.load b) fun r =>
  .seq (.free a) fun _ =>
  .seq (.free b) fun _ => .ret r

/-- A read and a failing CAS can use separate halves. Reassemble both
halves before writing and returning the old value. -/
def exchange (a old new : Val) : Expr :=
  .seq (.load a) fun v =>
  .seq (.cas a old new) fun _ =>
  .seq (.store a new) fun _ => .ret v

def parallel (v : Val) : Expr :=
  .seq (.alloc v) fun a =>
  .seq (.fork (.load a)) fun _ => .load a

section
variable [m : Model] [p : Program] [LogicFor (world p.code)]

theorem two_spec (v w : Val) (E : CoPset) :
    emp ⊢ TWP (two v w) @ E { r => ⌜r = w⌝ } := by
  unfold two
  iintro _
  wp_alloc a as Ha
  wp_alloc b as Hb
  wp_store Ha
  wp_load Hb
  wp_free Ha
  wp_free Hb
  wp_ret
  ipureintro
  rfl

theorem exchange_spec (a v old new : Val) (ne : v ≠ old) :
    a ↦ v ⊢ TWP (exchange a old new) { r => ⌜r = v⌝ ∗ a ↦ new } := by
  unfold exchange
  iintro H
  ihave ⟨Hl,Hr⟩ := split_read a v $$ [$H]
  wp_load Hl
  wp_cas_fail Hr with ne
  ihave H := join_read a v $$ [$Hl $Hr]
  wp_store H
  wp_ret
  iframe
  ipureintro
  rfl

theorem reader (a v : Val) : a ↦{1/2} v ⊢ TWP (Expr.load a) { emp } := by
  iintro H
  wp_load H
  iempintro

theorem parallel_spec (v : Val) : emp ⊢ TWP (parallel v) { r => ⌜r = v⌝ } := by
  unfold parallel
  iintro _
  wp_alloc a as H
  ihave ⟨Hl,Hr⟩ := split_read a v $$ [$H]
  ihave Hchild := reader a v $$ [$Hl]
  wp_fork Hchild
  wp_load Hr
  ipureintro
  rfl
end

section
local instance : Model := singleHeap
local instance : Program := ⟨Code.empty⟩
local instance : LogicFor (world Program.code) := .closed

/-- Quantification includes nonempty initial heaps and every fresh choice. -/
theorem two_total (h : State) (v w : Val) :
    (lang Code.empty).Total (two v w) h (fun r => r = w) :=
  total h (two_spec v w ⊤)

/-- Includes termination of the child under every scheduling choice. -/
theorem parallel_total (h : State) (v : Val) :
    (lang Code.empty).Total (parallel v) h (fun r => r = v) :=
  total h (parallel_spec v)
end

end Noel.HeapLang.Cells
