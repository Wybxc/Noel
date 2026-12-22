import Noel.Vault.Invariant
import Examples.Directory.Catalog
import Examples.Directory.Transition

namespace Noel.Registry.Reorder
open Ghost Catalog Connectives
open scoped Noel.Logic

abbrev extended := (bank FamilyKey (Saved Nat) ⊕ᵍ bank Transition.Key Transition.Edges) ⊕ᵍ
  bank Entry (Saved Unit) ⊕ᵍ Base

variable (g : Name FamilyKey) (k : Name Entry) (e : Name Transition.Key)

example (P : Nat → A) : Storable (collection g k P) := inferInstance

example (P : Nat → iProp extended) :
    Storable (Transition.edge e (saved k (P 0)) (collection g k P)) := inferInstance

theorem publish {s : Signature} [InG s Entry (Saved Unit)] [InG s FamilyKey (Saved Nat)]
    (P : Nat → iProp s) :
    (emp : iProp s) ⊢ₙ BasicUpdate.upd (someOf fun h : Name FamilyKey => collection h k P) :=
  savedPred_alloc FamilyKey (fun i => saved k (P i))

example (P : Nat → A) :
    (emp : A) ⊢ₙ BasicUpdate.upd (someOf fun h : Name FamilyKey => collection h k P) :=
  publish k P

example (P : Nat → iProp extended) :
    (emp : iProp extended) ⊢ₙ BasicUpdate.upd
      (someOf fun h : Name FamilyKey => collection h k P) :=
  publish k P

theorem install (N : Namespace) (E : CoPset) (P : Nat → iProp extended) :
    let body := Transition.edge e (saved k (P 0)) (collection g k P)
    body ⊢ₙ MaskedUpdate.shift E E (inv N body) :=
  inv_alloc E N (Transition.edge e (saved k (P 0)) (collection g k P))

example : True := by
  fail_if_success have _ := (inferInstance : InG resources Transition.Key Transition.Edges)
  fail_if_success have _ := (inferInstance : InG extended Entry (Saved Nat))
  trivial

end Noel.Registry.Reorder
