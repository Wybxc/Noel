import Noel.HeapLang.Model
import Noel.Carol.Display

/-! Opt into HeapLang points-to notation with `open scoped Noel.HeapLang`.
Both forms use the very same assertion and mask-independent ownership. -/
namespace Noel.HeapLang

instance calls (ρ : Code) : Carol.Local.Calls (lang ρ) := ⟨Expr.call⟩

scoped notation:50 a:51 " ↦{" q "} " v:51 => pointsTo a q v
scoped notation:50 a:51 " ↦ " v:51 => pointsTo a 1 v

end Noel.HeapLang
