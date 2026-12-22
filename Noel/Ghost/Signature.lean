import Noel.Ghost.Bank

/-! One declaration determines the resource algebra and its storable atoms.
Only the argument family is recursive in the syntax. `Val` may use its
parameter in either variance, since it is applied after forming codes. -/
namespace Noel.Ghost
open RA

structure Signature where
  Op : Type
  Arg : Op → Type
  Val : Type → Type
  alg : ∀ D, RA (Val D)
  emit : ∀ {D} (op : Op), (Arg op → D) → Val D

namespace Signature
instance (s : Signature) (D : Type) : RA (s.Val D) := s.alg D

abbrev plain (M : Type) [RA M] : Signature where
  Op := M
  Arg _ := Empty
  Val _ := M
  alg _ := inferInstance
  emit m _ := m

/-- A first-order algebra is a signature with no assertion arguments. -/
instance (M : Type) [RA M] : CoeDep Type M Signature := ⟨plain M⟩

def bank (Role : Type) (g : Signature) : Signature where
  Op := Ghost.Name Role × g.Op
  Arg x := g.Arg x.2
  Val D := Bank (g.Val D)
  alg _ := inferInstance
  emit x a := Bank.single x.1.index (g.emit x.2 a)

def sum (l r : Signature) : Signature where
  Op := l.Op ⊕ r.Op
  Arg := Sum.elim l.Arg r.Arg
  Val D := l.Val D ⊗ᵍ r.Val D
  alg _ := inferInstance
  emit := fun x => match x with
    | .inl o => fun f => ⟨l.emit o f,unit⟩
    | .inr o => fun f => ⟨unit,r.emit o f⟩

end Signature
open Signature
export Signature (bank)

scoped infixr:35 " ⊕ᵍ " => Signature.sum

/-- A single occurrence of `bank R g`. The same path selects both the
physical resource and the corresponding atom in the storage grammar. -/
class inductive InG : Signature → Type → outParam Signature → Type 1 where
  | here {g : Signature} {R : Type} : InG (bank R g) R g
  | left {l r g : Signature} {R : Type} (p : InG l R g) : InG (sum l r) R g
  | right {l r g : Signature} {R : Type} (p : InG r R g) : InG (sum l r) R g

variable {s g : Signature} {R : Type}

def InG.sub (D : Type) : {s : Signature} → InG s R g → SubG (Bank (g.Val D)) (s.Val D)
  | _, .here => SubG.refl _
  | _, .left p => (InG.sub D p).thenInto (SubG.left _ _)
  | _, .right p => (InG.sub D p).thenInto (SubG.right _ _)

/-- A consumer of the constructors of a signature. -/
abbrev El (s : Signature) (C A : Type) := (o : s.Op) → (s.Arg o → C) → A

def InG.restrict {C A : Type} : {s : Signature} → InG s R g → El s C A → El (bank R g) C A
  | _, .here, k => k
  | _, .left p, k => p.restrict (fun o f => k (.inl o) f)
  | _, .right p, k => p.restrict (fun o f => k (.inr o) f)

/-- Selection commutes with interpretation, for every code type. -/
theorem InG.read {D A B : Type} (p : InG s R g) (k : El s D A) (read : A → B)
    (out : s.Val D → B) (ok : ∀ x ds, read (k x ds) = out (s.emit x ds)) :
    ∀ x ds, read (p.restrict k x ds) = out ((p.sub D).put ((bank R g).emit x ds)) := by
  induction p with
  | here => exact ok
  | @left l r g R p ih =>
    exact ih (fun x ds => k (.inl x) ds) (fun v => out ⟨v,unit⟩)
      (fun x ds => ok (.inl x) ds)
  | @right l r g R p ih =>
    exact ih (fun x ds => k (.inr x) ds) (fun v => out ⟨unit,v⟩)
      (fun x ds => ok (.inr x) ds)

instance {g : Signature} {R : Type} : InG (bank R g) R g := .here
instance {l r g : Signature} {R : Type} [h : InG l R g] : InG (sum l r) R g := .left h
/-- One role selects one bank. An extension on the left preserves all
existing selections on the right. Give independent banks distinct roles. -/
instance (priority := default + 1) {l r g : Signature} {R : Type} [h : InG r R g] : InG (sum l r) R g := .right h

end Noel.Ghost
