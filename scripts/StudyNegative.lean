import Studies.Modularity.Presentation

/-! Run as a standalone file. Lean may generate a recovery declaration for
an invalid inductive, so this test must never be imported into the study. -/
namespace Noel.Study
/- A direct recursive use of the resource would fail positivity. -/
/-- error: (kernel) arg #1 of '_nested.Noel.Study.Agreement_1.mk' has a non positive occurrence of the datatypes being declared -/
#guard_msgs in
inductive Direct where
  | own : Agreement Direct → Direct

end Noel.Study
