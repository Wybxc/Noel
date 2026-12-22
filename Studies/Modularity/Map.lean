import Studies.Modularity.Ambient
import Examples.Map.Interface

/-! The ordinary map interface, with its stage implicit at every call. -/
namespace Noel.Study
open Carol Canon Traversal Iris.BI Iris.Std
open scoped Carol.Local

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A]

abbrev MapLaw (m : MapOp) (w : World (lang m) A) : Prop :=
  uniform w => ∀ (f : Tree → Expr) (g : Tree → Tree) (R : A) (xs : List Tree),
    Callback f g R ∗ R ⊢ WP (m f xs) { t => ⌜t = Tree.node (xs.map g)⌝ ∗ R }

theorem asMapSpec {m : MapOp} {w : World (lang m) A} (law : MapLaw m w) :
    MapSpec m w := by
  intro σ
  letI : Ambient w := ⟨σ⟩
  exact law

theorem copyBody {m : MapOp} {w : World (lang m) A}
    (law : MapLaw m w) (R : A) : uniform w => ∀ t : Tree,
    Callback Expr.copy id R ∗ R ⊢ WP (m Expr.copy t.children) { y => ⌜y = t⌝ ∗ R } := by
  wp_library
  intro t
  cases t with
  | node xs =>
    have call := law Expr.copy id R xs
    rw [List.map_id] at call
    exact call

theorem copy {m : MapOp} (w : World (lang m) A) (law : MapLaw m w) (R : A) (t : Tree) :
    letI := Local.ofWorld w
    R ⊢ WP (Expr.copy t) { y => ⌜y = t⌝ ∗ R } :=
  recursive w ⊤ Expr.copy (fun x => m .copy x.children) (fun _ => R)
    (fun x y => ⌜y = x⌝ ∗ R) (entry m)
    (fun σ => letI : Ambient w := ⟨σ⟩; copyBody law R) t

/- A closed caller selects a world once. No default permits silently
falling back to the closed stage during a group proof. -/
example {m : MapOp} (w : World (lang m) A) (law : MapLaw m w) (R : A) (t : Tree) :
    letI := Local.ofWorld w
    Callback Expr.copy id R ∗ R ⊢ WP (m Expr.copy t.children) { y => ⌜y = t⌝ ∗ R } := by
  letI := inWorld w
  exact copyBody law R t

end Noel.Study
