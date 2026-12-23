#import "layout.typ": *
#import "symbols.typ": *

= Implementing invariants with masked updates <invariants>

Both workers in @slot hold a copy of the invariant handle, yet the logic prevents two openings of the same invariant entry from being active at once. That restriction matters even when an opening reveals only the empty slot. Following the resources through a single opening and closing explains how the mask enforces it.

== A round trip through the invariant registry <satisfaction>

Start with the algebra $Res(U,C)$ from @signatures and its denotation $den(dot) : C -> asrt(Res(U,C))$. Following Iris @iris[§7.1], we take positive integers $iota$ as invariant names. Each namespace $ns$ determines an infinite set $ns^arrow.t$ of names, allowing a library to reserve a namespace without picking a particular entry in advance. Masks are sets of names supporting singletons, namespace closures, union and difference, with $top$ and $emptyset$ denoting the full and empty masks.

*Identifying an entry.* Alongside the user resource $U$, the algebra stores an exclusive table and a collection of handles, drawn with the dashed ownership boxes and fixed labels of @banks. The authority $tableauth(t)$ records a finite partial map $t$ from names to stored codes, while a handle $handle(iota,c)$ asserts that $t$ maps $iota$ to $c$. Handles combine by union and must agree wherever their domains overlap. When combined with the table, their union must lie inside its graph. Because handles survive the core operation, we have
$ handle(iota,c) tack.r always handle(iota,c), quad
  tableauth(t) sep handle(iota,c) tack.r pure(t(iota)=c). $
In the implementation, graphs are represented as relations, with functionality and finite support enforced through validity. That design avoids any need to decide equality of arbitrary formulas.

*Controlling access with tokens.* A persistent handle can be copied to any number of readers, so identity alone cannot stop two threads from opening the same entry at once. To govern who may hold an entry's contents, we attach two permissions to each name, one enabled and one disabled. The algebra counts each kind separately. A valid resource carries at most one of each kind at any name, and the core discards both. Only finitely many names may carry disabled permissions, whereas enabled permissions may cover the entire set of names.

Write $en(msk)$ for one enabled token at each name in $msk$, and $dis(iota)$ for the disabled token at $iota$. Adding the corresponding counts gives the laws below.
$ en(emptyset) both emp, quad dis(iota) sep dis(iota) tack.r fls, \
  en(msk) sep en(msf) both pure(msk inter msf = emptyset) sep en(msk union msf). $
Notice that an enabled token and a disabled token for the same name can coexist. We will need both.

#formal(<fig-world>)[World satisfaction, mask changes, and the invariant assertion exposed to clients. The table $t$ ranges over finite partial maps.][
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

*Opening and closing an entry.* The assertion $W$ of @fig-world, called *world satisfaction*, brings the table and its entries together. Formally, it takes the separating product over a list of entries with distinct keys. Follow one entry $(iota,c)$ through its two possible states.

While the entry is closed, the registry holds $dis(iota)$ together with the invariant body $den(c)$. To open the entry, the proof supplies $en(\{iota\})$ separately, from the tokens for its mask. Because two enabled tokens at $iota$ are incompatible, supplying $en(\{iota\})$ rules out the open disjunct. The proof can then place $en(\{iota\})$ into $W$ and extract $dis(iota)$ and $den(c)$.

While the entry is open, $W$ holds $en(\{iota\})$, which prevents any second opening of the same entry. When we close the entry, we must work with the *current* registry. The closing wand has to work even if the table has acquired other entries. Because the handle is persistent, it continues to identify the row and its stored code $c$ in that table. Supplying $dis(iota)$ rules out the closed disjunct, since two disabled tokens at $iota$ are incompatible. Returning $den(c)$ alongside $dis(iota)$ restores the closed disjunct and releases $en(\{iota\})$ back to the proof.

== Changing and restoring a mask <masks>

Combining $W$ with the enabled tokens for $msk$ yields $W_msk$, the shared assertion required for adequacy. Its role in the fancy update of @fig-world explains both mask parameters. We begin with the registry and the enabled tokens for $msk$, and the underlying basic update must return the registry and the tokens for $msf$ together with the result. When the two masks coincide we write $fupd(msk) P$. Boxing a wand into a fancy update gives the reusable view shift @iris[§7.2].

#formal(<fig-masks>)[Rules for changing masks. In the last rule the framed tokens establish disjointness at the output.][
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

The first five rules in @fig-masks follow the names from Iris @iris[Fig. 15]. Framing $W_msk$ around a basic update proves #rule-name[fup-upd], which in turn yields $P tack.r fupd(msk) P$. To compose two fancy updates, we feed the output $W_msf$ of the first into the wand of the second and compose the underlying basic updates. Monotonicity and framing follow directly from the corresponding laws for basic updates.

For the last two rules we need to know how masks are built out of enabled tokens. For #rule-name[fup-intro-mask], we split off $en(msk without msf)$ and store it inside the wand that restores the mask. Later, when the caller invokes that wand with $W_msf$, the two disjoint sets of tokens recombine into $en(msk)$. Simply discarding the difference would leave no way to rebuild the larger mask.

For #rule-name[fup-mask-frame], assume $msk inter D=emptyset$. We split the input into $W_msk$ and $en(D)$ and frame $en(D)$ across the inner update. When that update finishes, the resulting $W_msf$ coexists with $en(D)$, and the enabled-token law *proves* $msf inter D=emptyset$. That is precisely the hypothesis of the implication in the rule. The tokens then recombine to form $en(msf union D)$. The caller therefore needs to prove disjointness only at the input.

== From a registry entry to a semantic invariant <access>

The formula $rawinv(ns,c)$ from @representable gives us a handle for some name $iota$ in $ns$ with code $c$. Since the name is hidden, two such handles in the same namespace need not point to the same row. We derive allocation and access for this raw formula first, then hide the code itself.

*Allocating an entry.* Given the authority $tableauth(t)$, we can extend $t$ at a fresh name $iota in ns^arrow.t$ with code $c$, obtaining the new handle $handle(iota,c)$ and the disabled token $dis(iota)$. To verify that this update preserves frames, fix any compatible frame. It cannot contain a second table authority, and all of its handles agree with the old table $t$. Both the domain of $t$ and the disabled support of the frame are finite, whereas $ns^arrow.t$ is infinite. Choosing $iota$ outside their union preserves handle agreement and sets the disabled count at $iota$ to one, without touching any enabled token.

The newly created $dis(iota)$ and the supplied $den(c)$ form the closed branch of the new row in $W$. Both the mask and every existing row stay untouched, giving
$ den(c) tack.r fupd(msk) always den(rawinv(ns,c)). $
We can therefore allocate an invariant even when the mask would prevent us from opening it.

*Accessing an entry.* Assume $ns^arrow.t subset.eq msk$ and put $msf=rest$. Unpacking the hidden name $iota in ns^arrow.t$, we split the tokens for the namespace out of $en(msk)$, isolate $en(\{iota\})$, and use the handle to locate the row in $W$. Exchanging $en(\{iota\})$ yields $den(c)$ and $dis(iota)$. The closing wand holds onto $dis(iota)$, a copy of the handle and the enabled tokens for the rest of the namespace. This proves
$ den(rawinv(ns,c)) tack.r fupd(msk,msf) (den(c) sep
    (den(c) wand fupd(msf,msk) emp)). $
When the caller later returns $den(c)$, the handle pins down $c$ in the current table and $dis(iota)$ forces the open branch. Restoring the closed branch releases $en(\{iota\})$, which combines with the reserved namespace tokens and $en(msf)$ to rebuild $en(msk)$. Even though the handle is persistent, each closing consumes the disabled token produced by that particular opening.

#formal(<fig-inv-rules>)[Public invariant rules and physical atomicity. In #rule-name[inv-access], $msf = rest$. In #rule-name[wp-atomic], $J$ stands for either $wp$ or $twp$.][
  #named-rules(
    ("inv-alloc", $store(P,H) quad quad H tack.r P$, $H tack.r fupd(msk) inv(P,ns)$),
    ("inv-persist", $inv(P,ns) tack.r always inv(P,ns)$),
    ("inv-access", $ns^arrow.t subset.eq msk$, $inv(P,ns) tack.r fupd(msk,msf) (P sep (P wand fupd(msf,msk) emp))$),
    ("wp-atomic", $e " is physically atomic"$, $fupd(msk,msf) (J_msf thin e post(v. med fupd(msf,msk) Phi(v))) tack.r J_msk thin e post(Phi)$),
  )
]

*Hiding the code.* The final line of @fig-world pairs the handle for a stored code with a persistent conversion between its denotation and $P$. The resulting invariant $inv(P,ns)$ exposes $P$ directly to the client on both opening and closing.

#theorem[Invariant rules][
  The assertion $inv(P,ns)$ satisfies #rule-name[inv-alloc], #rule-name[inv-persist] and #rule-name[inv-access] in @fig-inv-rules.
]
#proof
The packing lemma of @storage yields a single code $c$, its persistent conversion and $den(c)$. We install $den(c)$ into the registry while framing the conversion across allocation. Since both the handle and the conversion are persistent, we may box their existential package, and persistence of $inv(P,ns)$ follows from idempotence of the box.

For access, unpack $c$ and apply the access rule for $den(rawinv(ns,c))$. One copy of the conversion turns the exposed $den(c)$ into $P$. A second copy retained inside the closing wand converts the returned $P$ back into $den(c)$ for the same code $c$.
#qed

In the slot example, the producer supplies the occupied branch when allocating the invariant, yet the winning worker returns the empty branch. A code that represented only the initial state would give the worker no way to close the invariant, which is why the stored code must capture the entire body.

== Opening an invariant for one physical step <atomic-access>

In @slot, the worker opened the invariant around a compare-and-swap and closed it before calling the job. To see why the boundary falls there, call an expression $e$ *physically atomic* when $e$ is a non-value and every step of $e$ leaves a value in the selected thread. The step may spawn children. An expression with no steps at all also meets this definition, so a proof of its weakest precondition must still establish reducibility.

To prove #rule-name[wp-atomic] in @fig-inv-rules, first apply the opening update to obtain the judgment at the inner mask $msf$, then unfold that judgment at the non-value $e$. The opening update composes with the first update of the step clause, taking the proof from $msk$ through $msf$ to $emptyset$. On any transition, the main residual is a value, so the value equation immediately exposes the closing update inside its postcondition. We compose the return from $emptyset$ to $msf$ with the restoration of $msk$, framing the new state and any forked children throughout. Had the residual been a non-value, the postcondition might still be many steps away, leaving no way to close the invariant right after the step.

For a load, the thread can return the cell unchanged. For a store, it must re-establish the invariant with the new contents. The slot's single comparison can behave either way. A successful comparison turns $a mapsto f$ into $a mapsto unit$, which satisfies the empty branch and leaves the worker with the private resource. An unsuccessful comparison observes $unit$ and leaves the cell untouched. In each case we can close the invariant with the empty branch, as required in @slot. Because the invariant closes before the call, the job runs with the original mask and may itself attempt to use the slot.

*Initializing the model.* Applying @adequacy also requires an initial resource before any invariants have been allocated. We build it jointly from the empty table, no handles, all enabled tokens, no disabled tokens and any valid user resource $u$. This combination is valid and satisfies $W_top sep Own(j(u))$, where $j$ embeds the user component. In the heap model, we split $u$ into the heap authority for $S(sigma)$ and the compatible resources used to establish the program judgment.

Nothing in this construction depends on the job's contract. The worker can close the invariant and keep the private cell before making any use of that contract. At the call itself, however, the worker needs a specification whose proof may in turn rely on the worker.
