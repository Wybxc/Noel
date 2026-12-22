import Iris.Std.Namespaces

/-! Only the storage boundary uses codes. A token points to a code,
never to the semantic assertion type. -/
namespace Noel.Vault

/-- U is fixed before forming the invariant resource. -/
inductive Formula (U : Type) where
  | pure (p : Prop)
  | own (x : U)
  | conj (p q : Formula U)
  | disj (p q : Formula U)
  | sep (p q : Formula U)
  | wand (p q : Formula U)
  | persist (p : Formula U)
  | all (p : Nat → Formula U)
  | ex (p : Nat → Formula U)
  | inv (N : Namespace) (p : Formula U)
  | saved (name : Nat) (p : Nat → Formula U)

end Noel.Vault
