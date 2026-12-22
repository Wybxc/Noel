import Examples.Directory.Roles

/-! The same agreement resource names individual assertions and
families. The collection is independent of the order of the banks. -/
namespace Noel.Registry.Catalog
open Ghost

inductive Entry
inductive FamilyKey

abbrev resources := Base ⊕ᵍ bank Entry (Saved Unit) ⊕ᵍ bank FamilyKey (Saved Nat)
abbrev A := iProp resources

abbrev collection {s : Signature}
    [InG s Entry (Saved Unit)] [InG s FamilyKey (Saved Nat)]
    (g : Name FamilyKey) (k : Name Entry) (P : Nat → iProp s) : iProp s :=
  savedPred g fun i => saved k (P i)

end Noel.Registry.Catalog
