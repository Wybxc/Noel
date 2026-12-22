import Noel.Program.Language

/-! Language-certified evaluation frames. A frame says which subprogram
runs next and how to continue after that subprogram returns a value. -/
namespace Noel.Language
variable {L : Language} {K J : L.Expr → L.Expr} {e a b : L.Expr}

theorem IsCtx.comp (outer : L.IsCtx K) (inner : L.IsCtx J) :
    L.IsCtx (fun x => K (J x)) where
  nonvalue hn := outer.nonvalue (inner.nonvalue hn)
  lift h := outer.lift (inner.lift h)
  reflect hn h := by
    obtain ⟨_, rfl, h₁⟩ := outer.reflect (inner.nonvalue hn) h
    obtain ⟨_, rfl, h₂⟩ := inner.reflect hn h₁
    exact ⟨_, rfl, h₂⟩

theorem IsCtx.pureStep (ctx : L.IsCtx K) (h : L.PureStep a b) :
    L.PureStep (K a) (K b) where
  nonvalue := ctx.nonvalue h.nonvalue
  progress s := ctx.lift (h.progress s)
  unique hs := by
    obtain ⟨_, rfl, hs'⟩ := ctx.reflect h.nonvalue hs
    obtain ⟨rfl, rfl, rfl⟩ := h.unique hs'
    exact ⟨rfl, rfl, rfl⟩

/-- A frontend nominates a single evaluation position. The result either
plugs directly into the hole or takes a certified pure step, e.g. a let
binding returning to its continuation. All choices require evidence. -/
class EvalFrame (L : Language) (whole : L.Expr) (part : outParam L.Expr)
    (plug : outParam (L.Expr → L.Expr)) (next : outParam (L.Val → L.Expr)) : Prop where
  ctx : L.IsCtx plug
  fill : plug part = whole
  resume : ∀ v, plug (L.ofVal v) = next v ∨ L.PureStep (plug (L.ofVal v)) (next v)

namespace EvalFrame
variable {k j : L.Val → L.Expr}

/-- For a context that simply receives its operand as a value. -/
theorem direct (ctx : L.IsCtx K) (e : L.Expr) :
    EvalFrame L (K e) e K (fun v => K (L.ofVal v)) :=
  ⟨ctx, rfl, fun _ => Or.inl rfl⟩

/-- Resume the innermost frame. Every surrounding frame stays in the program. -/
theorem descend (outer : EvalFrame L e a K k) (inner : EvalFrame L a b J j) :
    EvalFrame L e b (fun x => K (J x)) (fun v => K (j v)) where
  ctx := outer.ctx.comp inner.ctx
  fill := (congrArg K inner.fill).trans outer.fill
  resume v := (inner.resume v).imp (congrArg K) outer.ctx.pureStep

instance seq [L.HasSeq] {e : L.Expr} {k : L.Val → L.Expr} :
    EvalFrame L (HasSeq.seq (L := L) e k) e (fun x => HasSeq.seq (L := L) x k) k :=
  ⟨HasSeq.ctx k, rfl, fun v => Or.inr (HasSeq.ret v k)⟩

end EvalFrame
end Noel.Language
