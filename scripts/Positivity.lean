import Noel.Ghost.Agreement

/-! Run as a standalone file. Lean may generate a recovery declaration for
an invalid inductive, so this test must never be imported into the library. -/
namespace Noel.Ghost
/- A direct recursive use of the resource would fail positivity. -/
/-- error: (kernel) arg #1 of '_nested.Noel.Ghost.Agreement_1.mk' has a non positive occurrence of the datatypes being declared -/
#guard_msgs in
inductive Direct where
  | own : Agreement Direct → Direct

end Noel.Ghost
