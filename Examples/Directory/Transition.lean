import Noel.Ghost.Agreement

/-! A library can interpret two argument positions as an ordered pair.
The logical contract mentions only the two endpoint assertions. -/
namespace Noel.Registry.Transition
open Ghost Connectives
open scoped Noel.Logic

inductive Key

abbrev Edges : Signature where
  Op := Unit
  Arg _ := Bool
  Val D := Agreement (D × D)
  alg _ := inferInstance
  emit _ atEnd := Agreement.single (atEnd false, atEnd true)

variable {s : Signature} [InG s Key Edges]

abbrev edge (k : Name Key) (src dst : iProp s) : iProp s :=
  own k () (fun b : Bool => if b then dst else src)

theorem agree (k : Name Key) (a b c d : iProp s) :
    edge k a b ∗ₙ edge k c d ⊢ₙ Connectives.pure (a = c ∧ b = d) := by
  have law := own_agree (s := s) (g := Edges) k ()
    (fun i : Bool => if i then b else a) (fun i => if i then d else c) (by
      intro D x y h
      have e : (x false,x true) = (y false,y true) := Agreement.unique h
      funext i
      cases i
      · exact congrArg Prod.fst e
      · exact congrArg Prod.snd e)
  exact Complete.trans law (BI.pure_spec.mpr fun h _ =>
    BI.pure_intro ⟨congrFun h false,congrFun h true⟩)

end Noel.Registry.Transition
