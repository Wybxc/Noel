#import "layout.typ": *
#import "symbols.typ": *

= Invariants and masked updates <invariants>

The slot proof of @tour opens an invariant, takes a step and puts back a possibly different state of the slot. It has to preserve two kinds of identity. The name must still refer to the same invariant after another thread has run. And the assertion returned at closing must justify the very description that was installed. We now construct the shared assertion assumed in @adequacy.

== World satisfaction <satisfaction>

Take the resource $Res(U,C)$ of @signatures with an interpretation $den(dot) : C -> asrt(Res(U,C))$. Following the invariant construction in Iris @iris[§7.1], use positive integers as names $iota$. A namespace $ns$ determines an infinite set $ns^arrow.t$ of names. The masks form an algebra of sets of names supporting singletons, namespace closures, union and difference. Write $top$ and $emptyset$ for the full and empty sets. Libraries can choose disjoint namespaces without fixing individual names in advance.

*Table and handles.* Alongside the user resource $U$, maintain an exclusive table and a collection of handles. We use the dashed boxes of @resources, with fixed labels for components of this resource. The table assertion $tableauth(t)$ records a finite partial map $t$ from names to codes. A handle $handle(iota,c)$ asserts that the entry at $iota$ contains $c$. The table is exclusive. Handles compose by union, must agree at any common name and, in the presence of the table, must be contained in its graph. They survive the core operation, so
$ handle(iota,c) tack.r always handle(iota,c), quad
  tableauth(t) sep handle(iota,c) tack.r pure(t(iota)=c). $
The implementation represents graphs by relations. Validity enforces finite support and functionality. The proof never needs to decide equality of arbitrary codes.

*Tokens.* For each name two independent counters record the enabled and disabled permissions. Each is at most one on a valid resource. The core drops both. The disabled support must be finite, whereas the enabled support can be the entire set of names. Write $en(msk)$ for the characteristic function of $msk$ in the enabled component, and $dis(iota)$ for the singleton in the disabled component. Addition of counters gives
$ en(emptyset) both emp, quad dis(iota) sep dis(iota) tack.r fls, \
  en(msk) sep en(msf) both pure(msk inter msf = emptyset) sep en(msk union msf). $
Enabled and disabled tokens for the same name can coexist. The crucial restriction is on *two tokens of the same kind*.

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

*Location of the body.* The first line of @fig-world puts each entry of the table in one of two states. Follow the enabled token for one name $iota$ through an opening and a closing. The formalization takes the separating product over a list of entries with distinct keys.

For a closed entry the table's share of $W$ contains $dis(iota)$ and $den(c)$. The corresponding enabled permission may circulate outside $W$. When a thread supplies it, the left disjunct is impossible by exclusivity. The thread exchanges the permission for the body and the disabled token. The entry is now open. Conversely a thread holding the disabled token can rule out the closed disjunct when returning the body. This argument works against a newly supplied $W$. In particular it never assumes that the other entries have remained unchanged.

== Mask-changing updates <masks>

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

In @fig-world the fancy update of @adequacy takes the current world as an input and returns the next world along with its result. Boxing a wand into this update gives the reusable view shift @iris[§7.2]. When both masks are $msk$ we write $fupd(msk) P$. The first five rules in @fig-masks use the names from Iris @iris[Fig. 15].

The first four rules follow from basic updates. To lift a basic update, frame $W_msk$ around it. In particular, $P tack.r fupd(msk) P$. For composition give the output $W_msf$ of the first update to the wand of the second. Compose the two basic updates. Framing and monotonicity follow from the corresponding properties of the basic update.

The last two rules concern ownership of the mask itself. To make the round trip in #rule-name[fup-intro-mask], split off $en(msk without msf)$ and keep it in the restoring wand. The caller of that wand supplies $W_msf$, so the two pieces can be reassembled. Discarding the difference would lose the means of restoration.

For #rule-name[fup-mask-frame] suppose $msk inter D=emptyset$. Split the input into $W_msk$ and $en(D)$. Frame the latter across the update. Its coexistence with the output $W_msf$ *proves* the missing disjointness and allows the implication to be applied. The tokens now combine to give $en(msf union D)$. Thus the output disjointness need not be an extra side condition on the caller.

== From represented rows to semantic invariants <access>

The token in the penultimate line of @fig-world is precisely the interpretation of $rawinv(ns,c)$ from @representable. The token hides the individual name, so two tokens for the same namespace need not describe the same entry.

*Installation.* Given $tableauth(t)$ we can choose a fresh $iota in ns^arrow.t$ and update to an authority extended at $iota$ with $c$, a handle for the new entry and $dis(iota)$. To prove this frame-preserving update, fix a compatible frame. The frame cannot contain a second authority. Its handles all agree with the old table. Choose $iota$ outside the domain of the table and the disabled support of the frame. Both sets are finite. The extended table agrees with every old handle and with the new one. The disabled count at the fresh name becomes one. No enabled token has changed.

Use $den(c)$ with the new disabled token to close the entry. The old rows and the mask stay intact. We have proved
$ den(c) tack.r fupd(msk) always den(rawinv(ns,c)). $
Allocation requires no inclusion $ns^arrow.t subset.eq msk$. Access will require it.

#block(breakable: false)[
  *Access.* Suppose $ns^arrow.t subset.eq msk$ and write $msf=rest$. Pick the hidden name $iota$. Split off the enabled tokens for the namespace, use lookup to find the row, and give it the enabled singleton. Keep its disabled token, a copy of the handle and the enabled tokens for the rest of the namespace in a closing wand. This establishes
  $ den(rawinv(ns,c)) tack.r fupd(msk,msf) (den(c) sep
    (den(c) wand fupd(msf,msk) emp)). $
]
On closing, the handle finds the same code in the current table. The disabled token forces the open alternative. Deposit the body together with that token and recover the enabled singleton. It combines with the reserved tokens and $en(msf)$ to restore $en(msk)$. The disabled token makes this closing argument single-use. Retaining a copy of the handle does not duplicate the token.

#formal(<fig-inv-rules>)[Public invariant rules and physical atomicity. In #rule-name[inv-access], $msf = rest$. In #rule-name[wp-atomic], $J$ stands for either $wp$ or $twp$.][
  #named-rules(
    ("inv-alloc", $store(P,H) quad quad H tack.r P$, $H tack.r fupd(msk) inv(P,ns)$),
    ("inv-persist", $inv(P,ns) tack.r always inv(P,ns)$),
    ("inv-access", $ns^arrow.t subset.eq msk$, $inv(P,ns) tack.r fupd(msk,msf) (P sep (P wand fupd(msf,msk) emp))$),
    ("wp-atomic", $e " is physically atomic"$, $fupd(msk,msf) (J_msf thin e post(v. med fupd(msf,msk) Phi(v))) tack.r J_msk thin e post(Phi)$),
  )
]

*Hiding the representation.* The last line of @fig-world packages the token with a persistent conversion. A client can now state the opening and closing obligations using the same $P$ that appeared in the allocation proof.

#theorem[Invariant rules][
  The assertion $inv(P,ns)$ satisfies #rule-name[inv-alloc], #rule-name[inv-persist] and #rule-name[inv-access] in @fig-inv-rules.
]
#proof Pack the initial value as in @storage. Install $den(c)$, keeping the conversion as a frame. The two persistent assertions give the boxed existential. Persistence follows by idempotence. For access unpack $c$ and use the access rule for $den(rawinv(ns,c))$. One copy of the conversion changes the exposed $den(c)$ into $P$. In the closing wand a second copy changes $P$ back into $den(c)$. The code has stayed fixed throughout. #qed

For the one-shot slot the initial resource proves the occupied branch of a disjunction. A successful caller closes using the empty branch. The conversion has to work for *both* branches. Asking only for a code for the initial branch would leave the caller without a closing proof.

== Atomic access and initialization <atomic-access>

Call $e$ physically atomic if it is a non-value and every step of $e$ returns a value in the main thread. This property alone says nothing about the existence of a step. The program judgment must establish progress. To prove #rule-name[wp-atomic] in @fig-inv-rules, start from the judgment at $msf$ under the opening update. Unfold at the non-value. The opening update composes with the transition from $msf$ to $emptyset$ in the step clause. After any step, the main residual is a value. Its equation exposes the closing update, so we can compose the return from $emptyset$ to $msf$ with the restoration of $msk$. Frame the new state and the children across that restoration. With a non-value residual the postcondition might still be many steps away.

For a load this permits borrowing a cell and restoring it unchanged. For a store one must justify the new contents. For the slot's compare-and-swap, $a mapsto f$ becomes $a mapsto unit$ on success. That assertion alone suffices for the empty branch, leaving the winner the private permission. If the instruction observed $unit$, it changes nothing and the caller obtains no such permission. The closing update precedes the call through the returned closure. This accounts for the two Hoare triples in @slot.

Finally, start with an empty authoritative table, no handles, all enabled tokens, no disabled tokens and a valid user element $u$. This is a valid resource witnessing $W_top sep Own(j(u))$. Here $j$ embeds the user component. In the heap instance split $u$ into the heap authority and compatible client resources. The former supplies $S(sigma)$, the latter the precondition of a program proof. We have exactly the initialization premise of @adequacy. The table laws used in proving access and the initial resource used for adequacy are separate obligations. Both have now been discharged for this model.
