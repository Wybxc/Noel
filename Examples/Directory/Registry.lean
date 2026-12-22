import Examples.Directory.Catalog
import Noel.Carol.Tactics

/-! A registry implemented by an actual shared invariant. -/
namespace Noel.Registry.Catalog
open Ghost
open Carol Iris.BI Iris.Std
open scoped Noel.Logic Carol.Local

scoped instance : MaskedUpdate A := (Vault.store U).updates

/-- The issuer chooses the descriptor. Consumers see a predicate. -/
abbrev describes (k : Name Entry) (P : A) : A :=
  ∃ d, ⌜backend.meaning d = P⌝ ∗ receipt k d

theorem agrees (k : Name Entry) (P Q : A) :
    describes k P ∗ describes k Q ⊢ ⌜P = Q⌝ := by
  iintro ⟨⟨%d,%hd,Hd⟩,⟨%e,%he,He⟩⟩
  ihave %eq := unique (U := U) k d e $$ [$Hd $He]
  ipureintro
  exact hd.symm.trans ((congrArg backend.meaning eq).trans he)

def ns : Namespace := nroot.@(71 : Nat)

def body (k : Name Entry) (d : D) (c : Vault.Formula U) : Vault.Formula U :=
  .sep (backend.compile (note k d)) c

abbrev record (k : Name Entry) (P X : A) : A :=
  ∃ d, ⌜backend.meaning d = P⌝ ∗ V.withCode (□ X) (fun c => V.token ns (body k d c))

theorem save (k : Name Entry) (P X : A) :
    describes k P ∗ □ X ⊢ |={⊤}=> record k P X := by
  have pack : □ X ⊢ ∃ c, V.codec (□ X) c ∗ V.denote c := Vault.Storable.pack
  iintro ⟨⟨%d,%eq,Hd⟩,HX⟩
  icases pack $$ HX with ⟨%c,Hc,Hpayload⟩
  have put : receipt k d ∗ V.denote c ⊢ |={⊤}=> □ V.token ns (body k d c) :=
    (Vault.store U).install (Vault.store_valid U) ⊤ ns (body k d c)
  imod put $$ [Hd Hpayload] with #Htok
  · iframe
  imodintro
  iexists d
  isplit
  · ipureintro
    exact eq
  iexists c
  iframe ∗ #

/-- Open the very same code. Restore its denotation and the persistent
receipt before passing the callback to an arbitrary map implementation. -/
theorem read (k : Name Entry) (P X : A) :
    record k P X ⊢ |={⊤}=> describes k P ∗ □ X := by
  iintro ⟨%d,%eq,%c,Hc,Htok⟩
  letI : (Vault.store U).vault.Rep (V.denote (body k d c)) := ⟨body k d c,rfl⟩
  have take : V.token ns (body k d c) ⊢ |={⊤,⊤ \ nclose ns}=>
      (receipt k d ∗ V.denote c) ∗
        (receipt k d ∗ V.denote c -∗ |={⊤ \ nclose ns,⊤}=> emp) :=
    (Vault.store U).access (Vault.store_valid U)
      (N := ns) CoPset.subseteq_top (V.denote (body k d c))
  imod take $$ Htok with ⟨⟨Hd,Hpayload⟩,Hclose⟩
  have keep : receipt k d ⊢ □ receipt k d := reusable k d
  icases keep $$ Hd with #Hd
  have fromCode : V.codec (□ X) c ⊢ □ (V.denote c -∗ □ X) :=
    Noel.BI.and_intro Noel.BI.and_elim_l
      (Complete.trans Noel.BI.and_elim_r (Persistence.mono Noel.BI.and_elim_r))
  have toCode : V.codec (□ X) c ⊢ □ (□ X -∗ V.denote c) :=
    Noel.BI.and_intro Noel.BI.and_elim_l
      (Complete.trans Noel.BI.and_elim_r (Persistence.mono Noel.BI.and_elim_l))
  ihave #Hout := fromCode $$ Hc
  ihave #Hin := toCode $$ Hc
  icases Hout $$ Hpayload with #HX
  imod Hclose $$ [] with _
  · iframe #
    iapply Hin
    iframe #
  imodintro
  iframe #
  iexists d
  iframe #
  ipureintro
  exact eq

end Noel.Registry.Catalog
