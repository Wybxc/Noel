import Jingle.Std.Namespaces
import Noel.Ghost.Signature

namespace Noel.Vault

/-- One strictly positive grammar. Recursive arguments are codes even
when the corresponding algebra stores them in negative positions. -/
inductive Formula (s : Ghost.Signature) where
  | pure (p : Prop)
  | atom (op : s.Op) (children : s.Arg op → Formula s)
  | conj (p q : Formula s)
  | disj (p q : Formula s)
  | sep (p q : Formula s)
  | wand (p q : Formula s)
  | persist (p : Formula s)
  | all (p : Nat → Formula s)
  | ex (p : Nat → Formula s)
  | inv (N : Namespace) (p : Formula s)

end Noel.Vault
