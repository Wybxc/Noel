#import "layout.typ": *
#import "symbols.typ": *

= Implementing invariants with masked updates <invariants>

Either worker may open the slot invariant, even though both hold the same handle. The handle identifies an entry. The permission to open it comes from the mask. Keeping these roles separate lets us copy the handle without ever duplicating the contents of the slot.

== A round trip through the invariant registry <satisfaction>

In $Res(U,C)$ from @signatures each invariant has a name $iota$, a positive integer. Following Iris @iris[§7.1], a namespace $ns$ reserves an infinite set $ns^arrow.t$ of possible names. Masks are sets of names. We use singletons, namespace closures, union and difference, with $top$ and $emptyset$ the full and empty masks.

#formal(<fig-world>)[Opening and closing one entry $(iota,c)$ in a finite table $t$. The table and the persistent handle stay in place throughout the exchange.][
  *World satisfaction*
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
  *Fancy update and view shift*
  $ fupd(msk,msf) P &eqdef W_msk wand upd (W_msf sep P) \
    P shift(msk,msf) Q &eqdef always(P wand fupd(msk,msf) Q) $
  *Entry and invariant*
  $ den(rawinv(ns,c)) &eqdef exists iota in ns^arrow.t. med handle(iota,c) \
    inv(P,ns) &eqdef always exists c. med codec(P,c) sep den(rawinv(ns,c)) $
]

Alongside the user resource $U$, the algebra provides an exclusive authoritative table $tableauth(t)$ of names and codes. As with named resources in @banks, a persistent fragment identifies a particular entry. Handles must agree with one another and with the table, and survive the core, so
$ handle(iota,c) tack.r always handle(iota,c), quad
  tableauth(t) sep handle(iota,c) tack.r pure(t(iota)=c). $
Each name admits two exclusive tokens, one enabled $en(\{iota\})$ and one disabled $dis(iota)$. A valid resource can own both but cannot own two of either kind. The core discards both.

Write $en(msk)$ for one enabled token at each name in $msk$. These tokens combine by addition of their counts.
$ en(emptyset) both emp, quad dis(iota) sep dis(iota) tack.r fls, \
  en(msk) sep en(msf) both pure(msk inter msf = emptyset) sep en(msk union msf). $

*World satisfaction* $W$ in @fig-world describes the resources that accompany the table. The table itself contains only codes. When a row $(iota,c)$ is closed, $W$ holds the resources satisfying $den(c)$ and the disabled token. While that row is open, $W$ holds the enabled token.

Opening trades the mask's $en(\{iota\})$ for $den(c)$ and $dis(iota)$. The exchange must be possible since a second enabled token in $W$ would be incompatible with ours. The closing wand keeps $dis(iota)$, giving just one right to close. On return, this token rules out the closed branch of $W$. Even if the table has grown, the handle still identifies the row. Restoring $den(c)$ together with $dis(iota)$ releases the enabled token.

== Changing and restoring a mask <masks>

The *fancy update* in @fig-world takes $W_msk$ to $W_msf$ by a basic update and delivers the result alongside $W_msf$. This is the interpretation required in @adequacy. For equal masks we write $fupd(msk) P$. Boxing a wand into a fancy update defines the reusable *view shift* @iris[§7.2].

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

The first five rules in @fig-masks follow Iris @iris[Fig. 15]. In #rule-name[fup-intro-mask], shrinking $msk$ to $msf$ reserves $en(msk without msf)$ for restoration. In #rule-name[fup-mask-frame], carrying $en(D)$ through the inner update forces $msf inter D = emptyset$ at the output. The caller need only prove disjointness at the input. @registry-proof derives all six laws.

== From a registry entry to a semantic invariant <access>

The formula $rawinv(ns,c)$ from @representable hides the particular name $iota$ in the namespace $ns$. Two handles in the same namespace may refer to different rows.

*Allocation.* Extending $tableauth(t)$ at a fresh $iota in ns^arrow.t$ produces $handle(iota,c)$ and $dis(iota)$ without touching any enabled tokens (@registry-proof). Together with $den(c)$, the disabled token establishes the closed branch, giving
$ den(c) tack.r fupd(msk) always den(rawinv(ns,c)). $
We can allocate even when the mask is empty.

*Access.* Opening requires $ns^arrow.t subset.eq msk$. Set $msf = rest$. After unpacking $iota$, we use just $en(\{iota\})$ for the exchange. The closing wand reserves the other tokens $en(ns^arrow.t without \{iota\})$ together with the disabled token and a copy of the handle. This gives
$ den(rawinv(ns,c)) tack.r fupd(msk,msf) (den(c) sep
    (den(c) wand fupd(msf,msk) emp)). $
Reserving the rest of the namespace lets the caller recover the original mask without learning which name was chosen.

#formal(<fig-inv-rules>)[Public invariant rules and physical atomicity. In #rule-name[inv-access], $msf = rest$. In #rule-name[wp-atomic], $J$ stands for either $wp$ or $twp$.][
  #named-rules(
    ("inv-alloc", $store(P,H) quad quad H tack.r P$, $H tack.r fupd(msk) inv(P,ns)$),
    ("inv-persist", $inv(P,ns) tack.r always inv(P,ns)$),
    ("inv-access", $ns^arrow.t subset.eq msk$, $inv(P,ns) tack.r fupd(msk,msf) (P sep (P wand fupd(msf,msk) emp))$),
    ("wp-atomic", $e " is physically atomic"$, $fupd(msk,msf) (J_msf thin e post(v. med fupd(msf,msk) Phi(v))) tack.r J_msk thin e post(Phi)$),
  )
]

*Hiding the code.* The registry expects $den(c)$ back, while the caller promises to return $P$. The handle for $inv(P,ns)$ in @fig-world carries the persistent conversion that reconciles the two.

#theorem[Invariant rules][
  The assertion $inv(P,ns)$ satisfies #rule-name[inv-alloc], #rule-name[inv-persist] and #rule-name[inv-access] in @fig-inv-rules.
]
#proof
The packing lemma of @storage supplies $c$, the persistent conversion $codec(P,c)$ and $den(c)$. We install $den(c)$ and keep the conversion. Both the resulting handle and the conversion are persistent, so we can box the existential package. Idempotence of the box gives #rule-name[inv-persist].

For #rule-name[inv-access], unpack $c$ and open its entry. One copy of the conversion turns $den(c)$ into $P$. A second copy in the closing wand turns the returned $P$ back into $den(c)$ for that same code.
#qed

The winner in @slot returns the empty branch even though the producer installed the occupied branch. What stays fixed is the formula for the disjunction.

== Opening an invariant for one physical step <atomic-access>

An expression $e$ is *physically atomic* when it is a non-value and every step leaves a value in the selected thread, possibly spawning children. This definition includes stuck expressions. Their weakest precondition still requires reducibility.

For #rule-name[wp-atomic] in @fig-inv-rules, compose the opening update with the first update in $F$, moving from $msk$ through $msf$ to $emptyset$. After the step the main residual is a value. Its value equation exposes the closing update in the postcondition immediately. We can therefore compose the return from $emptyset$ to $msf$ with the restoration of $msk$, framing the new state interpretation and the children. With a non-value residual the postcondition might lie many steps ahead, too late to restore the invariant before the next step.

In @slot, the compare-and-swap is physically atomic, so #rule-name[wp-atomic] lets the worker open the slot invariant for the comparison. It must restore the mask before invoking the callback.

*Initialization.* The empty table, no handles, all enabled tokens, no disabled tokens and any valid user resource $u$ give a valid resource satisfying $W_top sep Own(j(u))$, where $j$ embeds the user algebra. In the heap model, $u$ supplies the heap authority for $S(sigma)$ and the resources required by the program proof.
