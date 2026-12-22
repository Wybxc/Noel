import Noel.Vault.Descriptor

/-! An extension defines its syntax once. Each assembly selects its
position in a finite sum, preserving the argument types by construction. -/
namespace Noel.Vault

inductive Position (s : Signature) : Signature → Type 1 where
  | here : Position s s
  | left {t u : Signature} (p : Position s t) : Position s (t.sum u)
  | right {t u : Signature} (p : Position s u) : Position s (t.sum u)

class InSig (s t : Signature) where
  position : Position s t

variable {s t : Signature} {D U B : Type}

def Position.restrict {t : Signature} : Position s t → Emitter t D U → Emitter s D U
  | .here, f => f
  | .left p, f => p.restrict fun a ds => f (.inl a) ds
  | .right p, f => p.restrict fun a ds => f (.inr a) ds

/-- Compose language inclusions without referring to any backing algebra. -/
def Position.thenInto {r : Signature} (p : Position r s) {t : Signature} :
    Position s t → Position r t
  | .here => p
  | .left q => .left (p.thenInto q)
  | .right q => .right (p.thenInto q)

/-- With both payload and result types fixed, emitters restrict contravariantly. -/
theorem Position.restrict_comp {r : Signature} (p : Position r s) (q : Position s t)
    (f : Emitter t D U) :
    (p.thenInto q).restrict f = p.restrict (q.restrict f) := by
  induction q with
  | here => rfl
  | left _ ih => exact ih (fun a ds => f (.inl a) ds)
  | right _ ih => exact ih (fun a ds => f (.inr a) ds)

def inject (s : Signature) [i : InSig s t] : Emitter s (Desc B t) (Desc B t) :=
  i.position.restrict (fun a ds => Desc.atom a ds)

/-- One source-level call applies the emitter at its chosen position.
This equality also specifies what an independent operation may rely on. -/
theorem readInject [RA B] [RA U] (b : Backend B t U) (s : Signature)
    [i : InSig s t] (a : s.Symbol) (ds : s.Arg a → Desc B t) :
    b.meaning (inject s a ds) =
      (Vault.vault U).own (i.position.restrict b.emit a ds) := by
  have go {r : Signature} (p : Position s r) (e : Emitter r (Desc B t) U)
      (build : Emitter r (Desc B t) (Desc B t))
      (h : ∀ x xs, b.meaning (build x xs) = (Vault.vault U).own (e x xs)) :
      b.meaning (p.restrict build a ds) = (Vault.vault U).own (p.restrict e a ds) := by
    induction p with
    | here => exact h _ _
    | left _ ih => exact ih _ _ fun x xs => h (.inl x) xs
    | right _ ih => exact ih _ _ fun x xs => h (.inr x) xs
  exact go i.position b.emit (fun x xs => Desc.atom x xs) (fun _ _ => rfl)

end Noel.Vault
