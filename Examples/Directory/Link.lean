import Examples.Map.Provider
import Examples.Directory.Client
import Examples.Directory.Registry

/-! Assemble the resources, storage protocol and recursive client. -/
namespace Noel.Registry.Catalog
open Ghost
open Carol Traversal Iris.BI Iris.Std
open scoped Noel.Logic Carol.Local

abbrev directory : Directory A :=
  ⟨naming resources Entry,record,save,read⟩

abbrev lease (k : Name Entry) (g : Name TicketRole) : A :=
  permit directory k (own g (view 1))

theorem leaseOf (k : Name Entry) (g : Name TicketRole) :
    saved k (own g (view 1)) ∗ own g (view 1) ⊢ lease k g :=
  Noel.BI.sep_left (saved_persist _ _)

abbrev ready : A := ∃ g k, lease k g

theorem allocate : (emp : A) ⊢ |={⊤}=> ready := by
  have vg : RA.valid (view 1) := ⟨1,Or.inl rfl,Or.inr rfl⟩
  iintro _
  imod (own_alloc resources TicketRole (view 1) vg) $$ [] with ⟨%g,Hg⟩
  · iempintro
  imod (saved_alloc Entry (own (s := resources) g (view 1))) $$ [] with ⟨%k,Hk⟩
  · iempintro
  imodintro
  iexists g,k
  iapply (leaseOf k g)
  iframe

def world : World (lang traverse) A where
  state _ := Vault.userOwn (s := resources) RA.unit
  forkPost _ := Connectives.emp

theorem client (t : Tree) :
    letI := Local.ofWorld world
    ready ⊢ WP (Expr.copy t) { y => ⌜y = t⌝ } := by
  letI := Local.ofWorld world
  iintro ⟨%g,%k,H⟩
  wp_apply (service directory world (traverse_spec world) k (own g (view 1)) t)
    using [H] as y ⟨%eq,_⟩
  ipureintro
  exact eq

theorem run (t : Tree) :
    letI := Local.ofWorld world
    emp ⊢ WP (Expr.copy t) { y => ⌜y = t⌝ } :=
  Complete.trans allocate (Complete.trans (MaskedUpdate.mono (client t)) (fupd_wp world))

/-- No abstract world, protocol, callback contract or ticket hypothesis remains. -/
theorem closed (t : Tree) : (lang traverse).Safe (.copy t) () (fun y => y = t) := by
  apply adequacy (Vault.model resources) world
  have valid : RA.valid (RA.unit : resources.User) := RA.unit_ok
  refine ⟨⟨Vault.start RA.unit, Vault.start_valid valid⟩,?_⟩
  exact Noel.BI.sep_right (Complete.trans Noel.BI.sep_emp.mpr (Noel.BI.sep_right (run t)))
    _ (Vault.start_pool (Vault.denote (s := resources)) valid)

end Noel.Registry.Catalog
