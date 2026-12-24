#import "layout.typ": *
#import "symbols.typ": *

= Invariant construction and access <invariants>

Let us return to the two threads sharing a bit in @resources. The invariant table records the tree $c_"bit"$ of @fig-bit, and each thread holds a persistent claim identifying this entry. Since the tree denotes $I$ exactly, converting between its denotation and the invariant body requires no additional evidence.

Suppose a thread opens the bit invariant and obtains ownership of the cell. If its persistent handle alone were sufficient to justify another opening, the thread could obtain a second full share simply by using another copy. We associate each invariant with a permission that the thread gives up on opening the invariant and recovers on closing it. The set of names for which these permissions are available is called a *mask*.

== World satisfaction and invariant access tokens <satisfaction>

Each row has a name $iota$, a positive integer. Following Iris @iris[§7.1], we group names in namespaces. A namespace $ns$ reserves an infinite set $ns^arrow.t$ of possible names, so a client can designate a namespace before the individual name is chosen. We write $msk$ and $msf$ for masks, $top$ for all names and $emptyset$ for none. For the moment, concentrate on a single name $iota$ in $msk$.

As in the construction of Iris @iris[Fig. 14], the state of the invariant table and the permissions to open its rows are themselves resources. The resource algebra $Res(U,C)$ contains an exclusive component $tableauth(t)$ recording the entire invariant table $t$. We call this component the *authority*. The claim $handle(iota,c)$ is a *fragment* that identifies one row. Like the agreement elements of @algebras, this fragment can be copied without changing its payload. Any authority compatible with it must record $c$ at $iota$.
$ handle(iota,c) tack.r always handle(iota,c), quad
  tableauth(t) sep handle(iota,c) tack.r pure(t(iota)=c). $
The table describes what to put back. We need a way to tell whether it has already been put back, without having to change the table or any of its outstanding fragments.

#formal(<fig-world>)[World satisfaction and invariant handles. Opening a row leaves the table $t$ and the handle unchanged.][
  *Invariant resources*
  $ tableauth(t) quad handle(iota,c) quad t : NN_(>0) fmap C $
  $ en(msk) quad msk subset.eq NN_(>0) quad quad ghost(D, gamma_(algebra("Dis"))) quad D subset.eq NN_(>0) med "finite" $
  *World satisfaction and the tokens for mask* $msk$
  $ W eqdef exists t. med tableauth(t) sep
    bigast_((iota,c) in t) (en(\{iota\}) or (dis(iota) sep den(c))) $
  $ W_msk eqdef pool(msk) $
  #grid(
    columns: (auto, auto, auto),
    align: center + horizon, column-gutter: 1.8em, row-gutter: 0.55em,
    [*Closed*], [], [*Open*],
    stack(dir: ttb, spacing: 0.73em,
      [$en(\{iota\})$ in the mask],
      [$dis(iota)$ in $W$],
      [$den(c)$ in $W$]),
    stack(dir: ttb, spacing: 0.8em,
      [$attach(arrow.r.long, t: "open")$],
      [$attach(arrow.l.long, b: "close")$]),
    stack(dir: ttb, spacing: 0.73em,
      [$en(\{iota\})$ in $W$],
      [$dis(iota)$ in the closing wand],
      [$den(c)$ with the caller]),
  )
  #v(0.45em)
  *Fancy update and reusable view shift*
  $ fupd(msk,msf) P &eqdef W_msk wand upd (W_msf sep P) \
    P shift(msk,msf) Q &eqdef always(P wand fupd(msk,msf) Q) $
  *Handle for a formula* $c$ *and invariant protecting* $P$
  $ den(rawinv(ns,c)) &eqdef exists iota in ns^arrow.t. med handle(iota,c) \
    inv(P,ns) &eqdef always exists c. med codec(P,c) sep den(rawinv(ns,c)) $
]

For each name there are two exclusive tokens, one *enabled* and one *disabled*. A valid resource may contain one of each, but never two of either kind. The assertion $W$ in @fig-world, called *world satisfaction*, combines the table authority with the resources held on behalf of its invariants. When a row $(iota,c)$ is closed, $W$ contains the disabled token for that name together with resources satisfying $den(c)$. While the row is open, $W$ contains the enabled token instead. The finite separating product combines the contributions of all the rows.

The mask supplies $en(msk)$, one enabled token for each available name. Enabled tokens may cover an infinite set, including $top$. Disabled tokens must have finite support. We will need this asymmetry when we allocate a fresh row.

Suppose the invariant for the shared bit is recorded as $(iota,c)$ and the available mask $msk$ contains this name. In the presence of $en(msk)$, the row cannot be in the open alternative of $W$, since that would require a second enabled token at $iota$. It must therefore contain the disabled token and the resources satisfying $den(c)$. Opening the invariant exchanges the enabled token at $iota$ for these resources. The caller can use the resources immediately. It keeps the disabled token in a *closing wand* that accepts the resources back. Until that wand is applied, the enabled token remains in $W$ and is unavailable for another opening.

When the caller restores the invariant, the disabled token in the closing wand rules out the closed alternative of $W$. The persistent handle still identifies the row, even if additional entries have been allocated in the meantime. Supplying the resources satisfying $den(c)$ and returning the disabled token to $W$ reestablishes the closed alternative. The enabled token is released, and the original permission to open the invariant becomes available again.

== Fancy updates and mask changes <masks>

Opening and closing an invariant are logical operations. They redistribute resources without changing the physical state of the program. We express this redistribution through a *fancy update* $fupd(msk,msf) P$. Given world satisfaction together with the permissions for $msk$, the update establishes $P$ and returns world satisfaction with the permissions for $msf$. @fig-world defines it using the basic update of @assertions. When the initial and final masks coincide, we abbreviate the update as $fupd(msk) P$. A boxed wand from a precondition into a fancy update gives a reusable *view shift* @iris[§7.2].

#formal(<fig-masks>)[Fancy update rules. We write $fupd(msk) P$ for $fupd(msk,msk) P$.][
  #named-rules(
    ("fup-upd", $upd P tack.r fupd(msk) P$),
    ("fup-mono", $P tack.r Q$, $fupd(msk,msf) P tack.r fupd(msk,msf) Q$),
    ("fup-trans", $fupd(msk,msf) (fupd(msf,msg) P) tack.r fupd(msk,msg) P$),
    ("fup-frame", $(fupd(msk,msf) P) sep R tack.r fupd(msk,msf) (P sep R)$),
    ("fup-intro-mask", $msf subset.eq msk$, $emp tack.r fupd(msk,msf) (fupd(msf,msk) emp)$),
    ("fup-mask-frame", $msk inter D=emptyset$,
      $fupd(msk,msf) (pure(msf inter D=emptyset) => P) tack.r fupd(msk union D,msf union D) P$),
  )
]

The basic update laws established in @assertions account for composition, monotonicity and framing of fancy updates. Changes to the mask additionally rely on the structure of the permission algebra. Composition adds the token counts, while the core discards both kinds of token. In terms of ownership assertions, the relevant laws are
$ en(emptyset) both emp, quad dis(iota) sep dis(iota) tack.r fls, \
  en(msk) sep en(msf) both pure(msk inter msf = emptyset) sep en(msk union msf). $

In #rule-name[fup-intro-mask], the inclusion $msf subset.eq msk$ allows us to set aside $en(msk without msf)$ while retaining world satisfaction with the smaller mask. These extra tokens provide precisely the resources needed for a subsequent update to restore the original mask.

The framing rule #rule-name[fup-mask-frame] allows a caller to retain access to a disjoint set $D$ of names while performing an update. At the start, the disjointness premise ensures that the tokens for $D$ can be separated from those for $msk$. Carrying $en(D)$ through the inner update also guarantees that $msf inter D=emptyset$ at its conclusion. Otherwise the returned resource would contain two enabled tokens for some name. This explains why the premise can use a fact about the *final* mask even though the caller proves disjointness only at the start. The first five rules in @fig-masks follow Iris @iris[Fig. 15]. The derivations of all six rules are given in @registry-proof.

== Invariant allocation and access rules <access>

Before either thread can open the shared-bit invariant, its creator has to allocate a row. A name absent from the table might still be in use. For example, a frame could contain the disabled token for that name.

The table is finite, and any compatible frame contains disabled tokens for only finitely many names. Since the namespace reserves infinitely many names, we can choose $iota in ns^arrow.t$ outside both finite sets. We extend $tableauth(t)$ with $(iota,c)$, obtaining $handle(iota,c)$ and $dis(iota)$ without modifying any enabled tokens (@registry-proof). This last point matters because the initial mask can contain *every* name. The resources satisfying $den(c)$ and the newly allocated disabled token suffice to establish the closed alternative of world satisfaction. Allocation is consequently possible under any mask, including the empty one.
$ den(c) tack.r fupd(msk) always den(rawinv(ns,c)). $

The formula $rawinv(ns,c)$ of @representable hides the name $iota$ inside $ns$. Two handles in the same namespace may well refer to different rows. To open one we ask for $ns^arrow.t subset.eq msk$, remove the whole namespace, and write $msf=rest$. After unpacking $iota$ we need only $en(\{iota\})$ for the exchange. The closing wand reserves $en(ns^arrow.t without \{iota\})$ along with the disabled token and a copy of the handle. We obtain
$ den(rawinv(ns,c)) tack.r fupd(msk,msf) (den(c) sep
    (den(c) wand fupd(msf,msk) emp)). $
The client can thus recover the entire mask without learning which name the thread used.

It remains to hide the formula. A client of $inv(P,ns)$ may have no way of knowing which formula the installer chose. We package the claim about the row together with a persistent conversion, as in @fig-world. On every opening the client receives $P$ and promises to return $P$. On both occasions the table deals only in $den(c)$.

#formal(<fig-inv-rules>)[Invariant rules with supported allocation (@fig-storage). In #rule-name[inv-access], $msf=rest$.][
  #named-rules(
    ("inv-alloc", $store(P,H) quad quad H tack.r P$, $H tack.r fupd(msk) inv(P,ns)$),
    ("inv-persist", $inv(P,ns) tack.r always inv(P,ns)$),
    ("inv-access", $ns^arrow.t subset.eq msk$, $inv(P,ns) tack.r fupd(msk,msf) (P sep (P wand fupd(msf,msk) emp))$),
  )
]

#theorem[Invariant rules][
  The assertion $inv(P,ns)$ satisfies #rule-name[inv-alloc], #rule-name[inv-persist] and #rule-name[inv-access] in @fig-inv-rules.
]
#proof
For #rule-name[inv-alloc], #rule-name[rep-pack] supplies a formula $c$, its persistent conversion $codec(P,c)$ and the resources satisfying $den(c)$. We allocate an entry for $c$ using these resources, retaining the conversion. Both the resulting handle and the conversion are persistent, so their separating conjunction can be packaged under an existential and boxed. The handle in @fig-world has the form $always Q$. Thus #rule-name[inv-persist] is the instance $always Q tack.r always always Q$ of #rule-name[box-idem] in @fig-base-rules. The body $P$ may describe exclusive ownership.

For #rule-name[inv-access], unpack the handle to obtain $c$ and its conversion, and open the corresponding entry. One copy of the conversion turns the denotation $den(c)$ into the promised assertion $P$. We retain a second copy in the closing wand, allowing a returned resource satisfying $P$ to be converted back into $den(c)$ for the very same formula. The closing wand for the entry then restores the original mask.
#qed

Suppose the cell initially contains $0$ and a thread has the full mask $top$. Opening the invariant in namespace $ns$ transfers ownership of the cell to the caller and removes $ns^arrow.t$ from the mask. In the case where the caller receives $d mapsto 0$, it can use that ownership to write $1$ and return the *other* disjunct of $I$. Returning this assertion to the closing wand restores the full mask. A subsequent read may open the invariant afresh, as may another thread using a copy of its handle. @atomic-access will show how to justify the store itself.

The nested invariants in @intro use disjoint namespaces $ns_1$ and $ns_2$. The inner invariant has handle $H=inv(I,ns_1)$ and uses the exact formula $c_"bit"$ for $I$. To install $K=inv(H,ns_2)$ we can use #rule-name[rep-box] of @fig-storage, since $H$ is persistent. We record the formula for truth and retain $H$ in the conversion. Opening $K$ now gives us $H$ and leaves $ns_1$ available. A second application of #rule-name[inv-access] gives us $I$. After the read we return $I$ to the inner closing wand and $H$ to the outer one, restoring the original mask.

In the example of @storage the conversion supplies the procedure specification even though the formula describes only the protected cell. To restore the invariant, the conversion accepts the protected assertion and extracts the resources described by the recorded formula. In each case the formula stays fixed even as the resources satisfying it change.

== Representation requirements for immediate access

The opening rule #rule-name[inv-access] gives the caller $P$ immediately, with no later modality. Such an access rule cannot in general be combined with unrestricted invariant allocation. Jung et al. @iris[§8.2, Thms. 8–9] show that removing the later from invariant access in Iris leads to a contradiction, even without general higher-order ghost state. Their abstract argument requires, among other premises, the ability to allocate an invariant with arbitrary body $P$ from $P$ alone.

This is the premise we give up. Taking $H=P$ in #rule-name[inv-alloc] still leaves us to establish $store(P,P)$. An instance of $P$ may give us everything we need in the current state and yet supply no reusable way to interpret future states.

This restriction leaves room for more than the assertions a formula can express exactly. The table can distinguish two formulas even when they have the same meaning. In @separation we use that observation to build an assertion which disagrees with each candidate formula on a resource chosen for that formula. The assertion is persistent, and an ordinary allocation supplies the evidence we need to install it. Thus even starting from $emp$ we can allocate an invariant whose body has no exact formula.

*Registry initialization.* With the empty table, no handles, all enabled tokens and no disabled tokens, any valid user resource $u$ gives a valid resource satisfying $W_top sep Own(j(u))$. In particular the registry can start empty, before any client has chosen the assertions it wants to protect.
