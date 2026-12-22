import Studies.Modularity.Map

/-! A separately compiled recursive client. It imports neither a traversal
implementation nor a concrete store or layout. -/
namespace Noel.Study
open Carol Canon Traversal Iris.BI Iris.Std
open scoped Carol.Local

open Lean in
run_cmd do
  for m in (← getEnv).header.moduleNames do
    for forbidden in #[`Examples.Map.Provider, `Studies.Modularity.Provider,
        `Studies.Modularity.Bank, `Studies.Modularity.Catalog, `Noel.Vault.Resource] do
      if forbidden.isPrefixOf m then throwError "Client depends on {m}"

/-- A key identifies an assertion. The service stores a name and a reusable
contract. The caller keeps the actual resource needed to use that contract. -/
structure Directory (A : Type) [Noel.BI A] [Persistence A] [MaskedUpdate A] where
  Key : Type
  names : Key → A → A
  agree : ∀ k P Q, names k P ∗ names k Q ⊢ ⌜P = Q⌝
  record : Key → A → A → A
  save : ∀ k P X, names k P ∗ □ X ⊢ |={⊤}=> record k P X
  read : ∀ k P X, record k P X ⊢ |={⊤}=> names k P ∗ □ X

variable {A : Type} [Noel.BI A] [Persistence A] [MaskedUpdate A] [Noel.Affine A]

abbrev permit (b : Directory A) (k : b.Key) (P : A) : A :=
  □ b.names k P ∗ P

abbrev contract [c : Local.Logic] (f : Local.Val → Local.Expr)
    (g : Local.Val → Local.Val) (R : Local.Assertion) : Local.Assertion :=
  ∀ x, { R } (f x) { y => ⌜y = g x⌝ ∗ R }

/-- Only the issuer chooses P. The operation receives an existential package. -/
abbrev package [c : Local.Logic] (b : Directory Local.Assertion)
    (k : b.Key) (f : Local.Val → Local.Expr) (g : Local.Val → Local.Val) :
    Local.Assertion :=
  ∃ P, b.record k P (contract f g (permit b k P))

variable {m : MapOp} {w : World (lang m) A} (b : Directory A)

/-- Without agreement, the callback would require an unrelated Q. -/
theorem dispatch (law : MapLaw m w) : uniform w =>
    ∀ (k : b.Key) (f : Tree → Expr) (g : Tree → Tree) (P : A) (xs : List Tree),
      package b k f g ∗ permit b k P ⊢
        WP (m f xs) { y => ⌜y = Tree.node (xs.map g)⌝ ∗ permit b k P } := by
  wp_library
  intro k f g P xs
  iintro ⟨⟨%Q,Hpacked⟩,#HP,Hdata⟩
  iapply wp_update
  imod (b.read k Q _) $$ Hpacked with ⟨HQ,#Hf⟩
  ihave %eq := b.agree k Q P $$ [$HQ $HP]
  subst Q
  imodintro
  iapply (law f g (permit b k P) xs)
  iframe ∗ #
  iunfold permit
  iframe ∗ #

theorem serviceBody (law : MapLaw m w) (k : b.Key) (P : A) :
    uniform w => ∀ t : Tree,
      Callback Expr.copy id (permit b k P) ∗ permit b k P ⊢
        WP (m Expr.copy t.children) { y => ⌜y = t⌝ ∗ permit b k P } := by
  wp_library
  intro t
  cases t with
  | node xs =>
    have call := dispatch b law k Expr.copy id P xs
    rw [List.map_id] at call
    rw [Tree.children]
    iintro ⟨Hf,#HP,Hdata⟩
    iapply wp_update
    imod (b.save k P (contract Expr.copy id (permit b k P))) $$ [Hf] with Hrecord
    · iframe ∗ #
    imodintro
    iapply call
    isplitr [Hdata]
    · iexists P
      iexact Hrecord
    iunfold permit
    iframe ∗ #

theorem service (w : World (lang m) A) (law : MapLaw m w)
    (k : b.Key) (P : A) (t : Tree) :
    letI := Local.ofWorld w
    permit b k P ⊢ WP (Expr.copy t) { y => ⌜y = t⌝ ∗ permit b k P } :=
  recursive w ⊤ Expr.copy (fun x => m .copy x.children) (fun _ => permit b k P)
    (fun x y => ⌜y = x⌝ ∗ permit b k P) (entry m)
    (fun σ => letI : Ambient w := ⟨σ⟩; serviceBody b law k P) t

end Noel.Study
