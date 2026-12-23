import Noel.HeapLang.Notation
import Noel.HeapLang.PrimitiveLaws
import Noel.Carol.Recursion

/-! Tactics select the spatial input by name. The certified evaluation
path and primitive contract determine all other parameters. -/
namespace Noel.HeapLang
open Carol Jingle.BI Jingle.Std
open scoped Carol.Local

scoped macro "wp_alloc " a:ident " as " h:ident : tactic =>
  `(tactic| wp_apply (HeapLang.alloc _) using [] as $a $h:ident)

scoped macro "wp_load " h:ident : tactic =>
  `(tactic| (wp_apply (HeapLang.load _ _ _) using [$h] as r ⟨%hr, $h:ident⟩; subst r))

scoped macro "wp_store " h:ident : tactic =>
  `(tactic| (wp_apply (HeapLang.store _ _ _) using [$h] as r ⟨%hr, $h:ident⟩; subst r))

scoped macro "wp_free " h:ident : tactic =>
  `(tactic| (wp_apply (HeapLang.free _ _) using [$h] as r %hr; subst r))

scoped macro "wp_cas " h:ident : tactic =>
  `(tactic| (wp_apply (HeapLang.cas _ _ _ _) using [$h] as r ⟨%hr, $h:ident⟩; subst r))

scoped macro "wp_cas_fail " h:ident " with " ne:term : tactic =>
  `(tactic| (wp_apply (HeapLang.cas_fail _ _ _ _ _ $ne) using [$h] as r ⟨%hr, $h:ident⟩; subst r))

scoped macro "wp_fork " h:ident : tactic =>
  `(tactic| (first
    | (wp_apply (HeapLang.spawn_total _) using [$h] as r %hr; subst r)
    | (wp_apply (HeapLang.spawn _) using [$h] as r %hr; subst r)))

theorem resume {ρ : Code} (v : Val) (k : Val → Expr) :
    (lang ρ).PureStep (.seq (.ret v) k) (k v) :=
  Language.HasSeq.ret (L := lang ρ) v k

scoped macro "wp_pure" : tactic =>
  `(tactic| (first
    | iapply (wp_pure_step _ (resume _ _))
    | iapply (Canon.Hypotheses.pureStep _ (resume _ _))
    | iapply (twp_pure_step _ (resume _ _))))

/-- Consume leading returns. Only unfold a closure when explicitly asked. -/
scoped macro "wp_pures" : tactic =>
  `(tactic| (wp_pure; repeat wp_pure))

scoped macro "wp_call " eq:term : tactic =>
  `(tactic| (first
    | iapply (wp_pure_step _ (entry $eq))
    | iapply (Canon.Hypotheses.pureStep _ (entry $eq))
    | iapply (twp_pure_step _ (entry $eq))))

variable [m : Model]

theorem split_read (a v : Val) : a ↦ v ⊢ a ↦{1/2} v ∗ a ↦{1/2} v :=
  BI.entails_of_eq (pointsTo_halves a v)

theorem join_read (a v : Val) : a ↦{1/2} v ∗ a ↦{1/2} v ⊢ a ↦ v :=
  BI.entails_of_eq (pointsTo_halves a v).symm

end Noel.HeapLang
