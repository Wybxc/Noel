#import "layout.typ": *
#import "symbols.typ": *

= Implementing invariant access with masked updates <invariants>

When the worker opened the slot in @slot, it exchanged part of its mask for the contents of the invariant and an obligation to restore them. The program logic used the same exchange to justify a physical step. We now construct the resources that make the exchange possible. Even if another thread has since allocated an invariant, the name of the slot must still identify the same registry entry when we close it. The assertion we return must in turn correspond to the formula stored there.

== The invariant registry and world satisfaction <satisfaction>

Take the algebra $Res(U,C)$ from @signatures, with a denotation $den(dot) : C -> asrt(Res(U,C))$. Following Iris @iris[§7.1], we use positive integers $iota$ as invariant names. A namespace $ns$ determines an infinite set $ns^arrow.t$ of such names. This lets a library reserve a namespace without choosing a particular entry in advance. Masks are sets of names supporting singletons, namespace closures, union and difference. We write $top$ and $emptyset$ for the full and empty masks.

*The identity of an entry.* In addition to the user resource $U$, the algebra contains an exclusive table and a collection of handles. We use the dashed ownership boxes of @banks with fixed labels for these components. The authority $tableauth(t)$ records a finite partial map $t$ from names to codes. A handle $handle(iota,c)$ asserts that $t$ maps $iota$ to $c$. Handles compose by union and must agree wherever their domains overlap. In the presence of the table, their union must be contained in its graph. Since a handle also survives the core operation, we have
$ handle(iota,c) tack.r always handle(iota,c), quad
  tableauth(t) sep handle(iota,c) tack.r pure(t(iota)=c). $
The implementation uses relations to represent graphs and enforces functionality and finite support through validity. This avoids any need to decide equality of arbitrary formulas.

*The right to open an entry.* A persistent handle can identify a row for any number of readers. To control who may obtain its contents, we associate two permissions with each name, one enabled and one disabled. The algebra counts each kind separately. A valid resource has at most one of each kind at a name, and the core discards both. Only finitely many names may carry disabled permissions, whereas enabled permissions may cover the entire set.

Write $en(msk)$ for one enabled token at each name in $msk$, and $dis(iota)$ for the disabled token at $iota$. Addition of the corresponding counts gives
$ en(emptyset) both emp, quad dis(iota) sep dis(iota) tack.r fls, \
  en(msk) sep en(msf) both pure(msk inter msf = emptyset) sep en(msk union msf). $
An enabled and a disabled token for the same name can coexist. In fact we will need both.

#formal(<fig-world>)[World satisfaction, mask change and the assertion exposed to clients. The table ranges over finite partial maps.][
  *World satisfaction*
  $ W eqdef exists t. med tableauth(t) sep
    bigast_((iota,c) in t) (en(\{iota\}) or (dis(iota) sep den(c))) $
  $ W_msk eqdef pool(msk) $
  *Fancy update and view shift*
  $ fupd(msk,msf) P &eqdef W_msk wand upd (W_msf sep P) \
    P shift(msk,msf) Q &eqdef always(P wand fupd(msk,msf) Q) $
  *Entry and invariant*
  $ den(rawinv(ns,c)) &eqdef exists iota in ns^arrow.t. med handle(iota,c) \
    inv(P,ns) &eqdef always exists c. med codec(P,c) sep den(rawinv(ns,c)) $
]

*Ownership of the invariant body.* The assertion $W$ of @fig-world, called *world satisfaction*, accounts for the table and each of its entries. The formalization takes the separating product over a list of entries with distinct keys. For a closed entry $iota$ with code $c$, the registry holds $dis(iota)$ and $den(c)$, while the enabled token is available outside $W$. A thread that supplies this enabled token rules out the first disjunct of the entry, since a second enabled token would be invalid. It can therefore exchange its token for the disabled token and the body.

The entry is now open and $W$ holds the enabled token. To close the entry, the thread supplies the disabled token, which rules out the closed branch in the *current* registry. Returning $den(c)$ along with that token restores the closed branch and frees the enabled token. The persistent handle identifies the row throughout this exchange, even if other threads have allocated or opened other entries.

== Changing and restoring a mask <masks>

Adding the enabled tokens for $msk$ to $W$ gives the shared assertion $W_msk$ required for adequacy. Its use in the fancy update of @fig-world explains both mask parameters. We start with the registry and the tokens for $msk$. The basic update must return the registry and the tokens for $msf$ along with the result. When the masks coincide we write $fupd(msk) P$. A boxed wand into a fancy update gives the reusable view shift @iris[§7.2].

#formal(<fig-masks>)[Rules for changing masks. The last rule obtains disjointness at the output from the framed tokens.][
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

The first five rules in @fig-masks use the names from Iris @iris[Fig. 15]. Framing $W_msk$ around a basic update proves #rule-name[fup-upd] and hence $P tack.r fupd(msk) P$. To compose two updates, supply the output $W_msf$ of the first to the wand of the second and compose the underlying basic updates. Monotonicity and framing follow from the corresponding laws for basic updates.

The last two rules depend on how the mask is represented. For #rule-name[fup-intro-mask], split off $en(msk without msf)$ and retain it in the wand that restores the mask. When the caller of that wand supplies $W_msf$, the two sets of tokens can be recombined. Merely discarding the difference would have made restoration impossible.

For #rule-name[fup-mask-frame] assume $msk inter D=emptyset$. Split the input into $W_msk$ and $en(D)$ and frame the latter across the update. The fact that the resulting $W_msf$ coexists with $en(D)$ *proves* $msf inter D=emptyset$. This is just what the implication in the rule requires. The tokens now combine to give $en(msf union D)$, so the caller need only establish disjointness at the input.

== From a registry entry to a semantic invariant <access>

The formula $rawinv(ns,c)$ of @representable denotes the existence of an entry in $ns$ for $c$. It hides the name $iota$ of the row, so even two handles in the same namespace need not refer to the same entry. We first derive allocation and access for this formula, then hide the code itself.

*Allocating an entry.* Given the authority $tableauth(t)$, we can extend $t$ at a fresh $iota in ns^arrow.t$ with code $c$ and obtain the new handle and $dis(iota)$. To see that this update preserves frames, fix a compatible frame. It contains no second authority and its handles agree with the old table. The table and the disabled support of the frame are both finite. Choosing $iota$ outside their union preserves agreement and keeps the new disabled count at one. No enabled token changes.

The disabled token and $den(c)$ now supply the closed branch of the new entry in $W$. The mask and the old rows stay intact, so
$ den(c) tack.r fupd(msk) always den(rawinv(ns,c)). $
Allocation can take place even when the namespace is unavailable for access.

*Accessing an entry.* Assume $ns^arrow.t subset.eq msk$ and put $msf=rest$. Given the hidden name $iota$, split off the tokens for the namespace and use the handle to locate the row. Exchange the enabled token at $iota$ for the body and the disabled token. The closing wand retains that token, a copy of the handle and the enabled tokens for the rest of the namespace. This proves
$ den(rawinv(ns,c)) tack.r fupd(msk,msf) (den(c) sep
    (den(c) wand fupd(msf,msk) emp)). $
When the caller returns $den(c)$, the handle identifies the code in the current table and the disabled token forces the open branch. Restoring the closed branch releases the enabled singleton. Combining it with the reserved tokens and $en(msf)$ restores $en(msk)$. Although the handle is persistent, each closing uses the disabled token acquired by this particular opening.

#formal(<fig-inv-rules>)[Public invariant rules and physical atomicity. In #rule-name[inv-access], $msf = rest$. In #rule-name[wp-atomic], $J$ stands for either $wp$ or $twp$.][
  #named-rules(
    ("inv-alloc", $store(P,H) quad quad H tack.r P$, $H tack.r fupd(msk) inv(P,ns)$),
    ("inv-persist", $inv(P,ns) tack.r always inv(P,ns)$),
    ("inv-access", $ns^arrow.t subset.eq msk$, $inv(P,ns) tack.r fupd(msk,msf) (P sep (P wand fupd(msf,msk) emp))$),
    ("wp-atomic", $e " is physically atomic"$, $fupd(msk,msf) (J_msf thin e post(v. med fupd(msf,msk) Phi(v))) tack.r J_msk thin e post(Phi)$),
  )
]

*Hiding the code.* The last line of @fig-world pairs the handle for a formula with a persistent conversion between its denotation and $P$. The resulting invariant exposes the assertion $P$ to the client on both opening and closing.

#theorem[Invariant rules][
  The assertion $inv(P,ns)$ satisfies #rule-name[inv-alloc], #rule-name[inv-persist] and #rule-name[inv-access] in @fig-inv-rules.
]
#proof The packing lemma of @storage gives a single code $c$, its persistent conversion and $den(c)$. Install $den(c)$, framing the conversion across allocation. Both the handle and the conversion are persistent, so we may box their existential package. Persistence of the resulting assertion follows from idempotence of the box.

For access, unpack $c$ and apply the rule for $den(rawinv(ns,c))$. One copy of the conversion takes the exposed $den(c)$ to $P$. A second copy inside the closing wand takes the returned $P$ to $den(c)$ for the same $c$. #qed

In the slot example the producer supplies the occupied branch at allocation, yet the winner will return the empty branch. This is why we need a representation of the whole body. A code that described only the initial state would give the worker no way to close the invariant.

== Using an invariant for one physical step <atomic-access>

The worker used the invariant around a compare-and-swap and closed it before calling the job. To see why the boundary falls there, call $e$ *physically atomic* when it is a non-value and every step of $e$ returns a value in the main thread. This condition allows the case where $e$ is stuck. The program judgment must still establish reducibility.

For #rule-name[wp-atomic] in @fig-inv-rules, first use the opening update to obtain the judgment at the inner mask $msf$. Unfold that judgment at the non-value. The opening composes with the first update of the step clause, taking the proof from $msk$ through $msf$ to $emptyset$. On any transition the main residual is a value, so the value equation immediately exposes the closing update in its postcondition. We can compose the return from $emptyset$ to $msf$ with the restoration of $msk$, framing the new state and the children throughout. With a non-value residual the postcondition might still be many steps away.

For a load we can return the cell unchanged. For a store we have to justify the invariant with the new contents. In the slot both cases arise in a single instruction. A successful comparison changes $a mapsto f$ to $a mapsto unit$, which suffices for the empty branch and leaves the worker with the private resource. An unsuccessful comparison observes $unit$ and leaves the cell unchanged. These are exactly the closures required by the two triples in @slot. The subsequent call runs with the original mask, so the job may itself attempt to use the slot.

*Initializing the model.* To apply @adequacy we also need an initial resource, before any invariants have been allocated. Start with the empty table, no handles, all enabled tokens, no disabled tokens and any valid user resource $u$. The result is valid and satisfies $W_top sep Own(j(u))$, where $j$ embeds the user component. In the heap model we split $u$ into the heap authority for $S(sigma)$ and the compatible resources used to establish the program judgment.

We have now justified the invariant rule without assuming a contract for the job. The remaining circularity concerns what happens after the comparison, when the worker has the right input and must justify the call.
