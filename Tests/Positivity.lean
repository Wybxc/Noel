import Lean.Elab.Command
import Noel.Ghost.Agreement

/-! Lean rejects the direct recursive resource. Discard the recovery declaration
so that importing this negative test cannot introduce an axiom. -/
namespace Noel.Ghost

/-- error: (kernel) arg #1 of '_nested.Noel.Ghost.Agreement_1.mk' has a non positive occurrence of the datatypes being declared -/
#guard_msgs in
set_option hygiene false in
run_cmd Lean.withoutModifyingEnv do
  Lean.Elab.Command.elabCommand (← `(inductive Direct where
    | own : Agreement Direct → Direct))

end Noel.Ghost
