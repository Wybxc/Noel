import Examples.Map.Provider
import Examples.Directory.Client
import Examples.Directory.Registry

/-! Assemble the resources, storage protocol and recursive client. -/
namespace Noel.Registry.Catalog
open Ghost
open Carol Traversal Iris.BI Iris.Std
open scoped Noel.Logic Carol.Local

abbrev directory : Directory A :=
  ⟨Name Entry,Vault.Named.names backend,Vault.Named.agree backend,record,save,read⟩

abbrev lease (k : Name Entry) (g : Name TicketRole) : A :=
  permit directory k (own g (view 1))

theorem leaseOf (k : Name Entry) (g : Name TicketRole) :
    receipt k (ticket g) ∗ own g (view 1) ⊢ lease k g := by
  have promote : receipt k (ticket g) ⊢ □ receipt k (ticket g) :=
    reusable k (ticket g)
  iintro ⟨Hk, Hg⟩
  icases promote $$ Hk with #Hk
  iunfold lease
  iunfold permit
  isplitr [Hg]
  · imodintro
    iexists (ticket g)
    iframe #
    ipureintro
    exact readTicket g
  iexact Hg

abbrev ready : A := ∃ g k, lease k g

theorem allocate : (Connectives.emp : A) ⊢ₙ BasicUpdate.upd ready := by
  have vg : RA.valid (view 1) := ⟨1,Or.inl rfl,Or.inr rfl⟩
  refine Complete.trans (own_alloc U TicketRole _ vg 0)
    (Complete.trans (BasicUpdate.mono (Noel.BI.some_elim fun g => ?_)) BasicUpdate.trans)
  refine Complete.trans Noel.BI.and_elim_r (Complete.trans Noel.BI.emp_sep.mpr ?_)
  refine Complete.trans (Noel.BI.sep_left (publish U Entry (ticket g))) ?_
  refine Complete.trans BasicUpdate.frame_right (BasicUpdate.mono ?_)
  change (∃ k, receipt k (ticket g)) ∗ own g (view 1) ⊢ ready
  iintro ⟨⟨%k,Hk⟩,Hg⟩
  iexists g,k
  iapply (leaseOf k g)
  iframe

def world : World (lang traverse) A where
  state _ := V.own RA.unit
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

private theorem bring {P : A} (E : CoPset) :
    BasicUpdate.upd P ⊢ₙ (Vault.store U).shift E E P := by
  rw [Vault.Store.shift_eq]
  apply Noel.BI.wand_intro
  exact Complete.trans BasicUpdate.frame_right (BasicUpdate.mono Noel.BI.sep_symm)

theorem run (t : Tree) :
    letI := Local.ofWorld world
    emp ⊢ WP (Expr.copy t) { y => ⌜y = t⌝ } :=
  Complete.trans allocate (Complete.trans (bring ⊤)
    (Complete.trans (MaskedUpdate.mono (client t)) (fupd_wp world)))

/-- No abstract world, protocol, callback contract or ticket hypothesis remains. -/
theorem closed (t : Tree) : (lang traverse).Safe (.copy t) () (fun y => y = t) := by
  apply adequacy (Vault.store U) world
  have valid : RA.valid (RA.unit : U) := RA.unit_ok
  refine ⟨⟨Vault.start RA.unit, Vault.start_valid valid⟩,?_⟩
  exact Noel.BI.sep_right (Complete.trans Noel.BI.sep_emp.mpr (Noel.BI.sep_right (run t)))
    _ (Vault.start_pool valid)

end Noel.Registry.Catalog
