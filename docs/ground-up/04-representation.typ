#import "layout.typ": *
#import "symbols.typ": *

= Supported and exact representations <storage>

Suppose we now protect the cell at $d$ with a lock. Each thread that acquires the lock may run a client procedure that requires the cell and promises to return it with its original contents. To justify the call, the thread needs the ownership of the cell together with a specification of the procedure, say $Q$. The client who sets up the lock has proved $Q$ once and for all. We would like acquisition to yield
$ P = (d mapsto v) sep always Q $
and release to accept the same assertion. We already have a formula for $d mapsto v$, but the lock implementation need not know the definition of $Q$, let alone whether it admits an exact representation.

Follow the cell through one acquisition and release. The acquiring thread must wait for the previous holder to give up the cell. All threads, however, can use the specification at once. When the client first establishes the lock invariant it can arrange for the lock handle to carry a copy of $always Q$. On acquisition the thread combines that copy with the cell to obtain $P$. On release it returns the cell and keeps the specification for subsequent acquisitions. It suffices to record a formula for the cell in the table.

== Persistent conversion evidence

Consider an invariant with an arbitrary body $P$ and suppose its table entry records a formula $c$. Opening the invariant makes the resources satisfying $den(c)$ available to the caller, but the invariant interface promises the assertion $P$. The handle must therefore provide evidence that converts $den(c)$ into $P$. Closing the invariant requires the converse conversion, since the table still records the same formula $c$ and expects its denotation to be restored. In the lock example, $den(c)=d mapsto v$. The conversion used on acquisition supplies a copy of $always Q$, while the one used on release discards this part of $P$.

The *separating equivalence* of Iris @ibi expresses the availability of conversions in both directions.
$ (P wandboth S) eqdef (P wand S) and (S wand P). $
Mutual entailment $P both S$ says that two assertions agree on every resource. A separating equivalence is itself an assertion. Its validity can depend on additional resources that enable the conversions. The persistent contract in the lock, for instance, justifies the wand from $d mapsto v$ to $P$. The wand still requires a separate input, so evidence that the conversion is possible gives no thread access to the cell on its own.

#formal(<fig-storage>)[Supported representations. In #rule-name[pack], the same code appears in the reusable conversion and in the initial invariant body.][
  *Separating equivalence and supported representation*
  $ (P wandboth Q) eqdef (P wand Q) and (Q wand P) $
  $ P med "is representable under support" med H quad "iff" quad store(P,H) $
  *Consequences*
  #named-rules(
    ("exact", $(store(P,emp)) quad "iff" quad exists c. med den(c)=P$),
    ("support", $store(always P,always P)$),
    ("pack", $store(P,H) quad quad H tack.r P$, $H tack.r exists c. med codec(P,c) sep den(c)$),
  )
]

Let $H$ describe the resources available when an invariant is established. We say that $P$ is *representable under support $H$* if
$ store(P,H). $
Thus $H$ must supply both a formula and a boxed separating equivalence between $P$ and its denotation. The box ensures that the conversion can be retained in the handle and reused whenever the invariant is opened or closed. The resources described by $H$ need not themselves be persistent, nor does the conversion make the resources supplied to either of its wands duplicable. Since the existential quantifier lies within the entailment, different resources satisfying $H$ may justify different formulas $c$. Once we have chosen a formula and recorded it in the table, the corresponding conversion must continue to work with that particular formula.

Exact representability is sufficient for representation under any support, since an exact formula requires no additional evidence. At the other extreme, #rule-name[support] in @fig-storage uses the formula for truth. Here $always Q$ can be represented by this formula under support $always Q$. The forward wand simply discards the contract, while the backward wand recovers it from the persistent evidence. We cannot use the same method to represent full ownership of the cell. The backward conversion would have to recover that ownership from the core of the installer's resource, which retains no full share. We cannot hide exclusive ownership in a duplicable handle.

This also explains a limitation of supported representations. Different persistent assertions can be represented by the very same formula for truth, each under its own support. The formula in isolation therefore need not identify the assertion it represents. For a lock this is harmless. We will see in @signatures why it matters for agreement on a saved proposition.

== Initial resources and composition of representations

For the lock we can take $H=P$. This choice might seem to use the cell twice. We have used $H$ to choose a representation and still have to supply the resources described by the formula. Asking the creator for $H sep H$ would make installation impossible whenever $H$ includes the full cell. Fortunately, the conversion extracted from $H$ is persistent, even when $H$ itself is not.

#lemma[Packing the initial body][
  If $store(P,H)$ and $H tack.r P$, then
  $ H tack.r exists c. med codec(P,c) sep den(c). $
]

#proof Fix a resource satisfying $H$. Both premises hold on this same resource, giving us $P$ together with a formula $c$ and its persistent conversion in additive conjunction. By the core law $always S and P tack.r always S sep P$ from @assertions, we may separate the conversion from $P$ without dividing the resources needed to establish $P$. The conversion can itself be duplicated. We retain one copy and apply the forward wand of the other to $P$, obtaining $den(c)$ as required. #qed

A library can build representations of larger assertions from smaller ones. With common support $H$, we can combine codes for $P$ and $Q$ using $sep$, $and$, $or$ or $wand$. For separating conjunction, we may also combine separate supports as $H_1 sep H_2$. To see why the magic wand requires both directions of conversion, let $c$ and $d$ represent $P$ and $Q$, respectively. Suppose we hold $P wand Q$ and receive an input satisfying $den(c)$. We first apply the backward conversion to obtain $P$, then apply the wand to obtain $Q$, and finally apply the forward conversion to obtain $den(d)$. The resulting transformation establishes $den(c) wand den(d)$. Reversing the directions of both conversions proves the converse transformation.

A counter described by an existential assertion might be opened with witness $7$ and closed with witness $8$. A representation of the case for $7$ would not give us the conversion needed to close the invariant at $8$. For either natural-number quantifier, it suffices to have $store(P(n),H)$ for every $n$. At a resource satisfying $H$, we can choose a formula for each index. Since all the associated conversions hold at the core of the same resource, we can use them to convert in either direction for any index required by the quantified assertion. If the representations instead have individual supports $H(n)$, the assertion $forall n. med H(n)$ suffices for both binders. In general $exists n. med H(n)$ gives us only one of the conversions.

== Exact representations

Suppose we need the formula to identify the assertion by itself. We can take the support to be $emp$, but the existential quantifier within the entailment still appears to permit the choice of formula to vary from one resource to another. It suffices to look at the choice made at the unit.

#theorem[Empty support][
  In the model of upward-closed predicates on valid resources, an assertion has a representation with empty support if and only if it has an exact representation.
  $ (tack.r exists c. med codec(P,c)) quad "iff" quad exists c. med den(c)=P. $
]

#proof Evaluate the entailment at the valid unit $eps$ to obtain a formula $c$ whose boxed conversion holds at $eps$. Every valid resource extends $eps$, so the same conversion holds everywhere. Eliminating the box gives both wands at $eps$. For any valid resource $r$ satisfying $P$, the identity $eps dot r = r$ allows us to supply $r$ to the forward wand and obtain $r ⊨ den(c)$. The backward wand yields the reverse inclusion, and extensionality gives $den(c) = P$. Conversely, if $den(c) = P$, both wands are identities that hold at every core and hence require no support. #qed

The lock illustrates how a library can take advantage of support without knowing whether $Q$ has an exact formula. There is also a strict mathematical difference between the two notions. Once we have constructed the invariant interface, we can exhibit an invariant that can be allocated from $emp$ even though its body has no exact representation (@separation).

It remains to account for the transfer of ownership itself. When one thread opens an invariant, other threads must be prevented from opening it again until the first has restored the resources described by the same formula.
