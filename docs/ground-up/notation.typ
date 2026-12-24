#import "layout.typ": *
#import "symbols.typ": *

#show: appendix
= Notation <notation>

#let notation(..entries) = {
  set ref(supplement: none)
  let cells = ()
  for entry in entries.pos() {
    if type(entry) == str {
      cells.push(table.cell(colspan: 3, inset: (top: 9pt, bottom: 4pt),
        emph(entry)))
    } else {
      let (term, meaning, sect) = entry
      cells += (term, meaning, sect)
    }
  }
  set par(first-line-indent: 0pt, justify: false)
  table(
    columns: (0.98fr, 1.98fr, auto),
    inset: (x: 2pt, y: 4.0pt), align: (left + horizon, left + horizon, right + horizon),
    stroke: none,
    table.header(table.hline(stroke: 0.55pt), [Notation], [Meaning], [Section],
      table.hline(stroke: 0.35pt)),
    ..cells, table.hline(stroke: 0.55pt),
  )
}

#notation(
  "Resource algebras",
  ([$M, a, b, c, eps$], [Algebra, elements, and unit], [@algebras]),
  ([$a dot b, Valid(a), abs(a)$], [Composition, validity, and core], [@algebras]),
  ([$a incl b$], [Extension, $exists c. med b=a dot c$], [@algebras]),
  ([$a leadsto B, a leadsto b$], [Frame-preserving update to a set or a single element], [@algebras]),
  ([$ex(x), ag(x)$], [Exclusive and agreement elements], [@algebras]),
  ([$auth a, frag b$], [Authority and fragment], [@ordinary]),
  ([$K fmap M$], [Finite partial maps], [@banks]),
  ([$ghost(a,gamma,ra: M_i), ghost(a,gamma)$], [Ownership of $a$ at name $gamma$ in component $i$], [@banks]),
  ([$ell mapsto v, ell mapsto_q v$], [Full and fractional heap ownership], [@heap]),
  "Assertions and entailment",
  ([$A, iProp_Sigma$], [Assertion space for signature $Sigma$], [@signature]),
  ([$P tack.r Q, P both Q$], [Entailment and mutual entailment], [@assertions]),
  ([$tack.r P, r ⊨ P$], [$emp tack.r P$ and satisfaction at a valid resource], [@assertions]),
  ([$pure(phi), emp, tru, fls$], [Pure assertion, unit, truth, and falsity], [@assertions]),
  ([$P and Q, P or Q, P => Q$], [Additive connectives], [@assertions]),
  ([$P sep Q, P wand Q$], [Separating conjunction and implication], [@assertions]),
  ([$Own(a), always P$], [Resource ownership and reusable assertion], [@assertions]),
  ([$upd P$], [Basic update], [@assertions]),
  ([$mu F, nu F$], [Least and greatest fixed points], [@pure-programs]),
  ([$A^Gamma, X <= Y$], [Families and pointwise entailment], [@assertions]),
  ([$exists_f, f^*, forall_f$], [Left adjoint, substitution, and right adjoint], [@indexed]),
  "Representations",
  ([$Op, Arg(o), emit_D$], [Operations, argument positions, and resource interpretation at $D$], [@signature]),
  ([$C_Sigma, U_Sigma, R_Sigma$], [Codes, user resources, and full resources], [@signature]),
  ([$f_!, f^*$], [Extension and restriction along a resource embedding $f$], [@embeddings]),
  ([$den(c)$], [Denotation of code $c$], [@representable]),
  ([$P wandboth Q$], [Separating equivalence $(P wand Q) and (Q wand P)$], [@storage]),
  ([$codec(P,c)$], [Persistent conversion between $P$ and $den(c)$], [@storage]),
  ([$store(P,H)$], [$H tack.r exists c. med codec(P,c)$], [@storage]),
  ([$gamma saved P$], [Proposition or family saved at $gamma$], [@receipts, @arities]),
)

#pagebreak(weak: true)
#notation(
  "Invariants and updates",
  ([$iota, ns, ns^arrow.t$], [Invariant name, namespace, and set of names in the namespace], [@satisfaction]),
  ([$msk, msf, top, emptyset$], [Masks, full mask, and empty mask], [@satisfaction]),
  ([$en(msk), dis(iota)$], [Enabled and disabled tokens], [@satisfaction]),
  ([$tableauth(t), handle(iota,c)$], [Table authority and entry handle], [@satisfaction]),
  ([$W, W_msk=pool(msk)$], [World satisfaction alone and with the tokens for $msk$], [@satisfaction]),
  ([$fupd(msk,msf) P, fupd(msk) P$], [Fancy update from $msk$ to $msf$, or from $msk$ to itself], [@masks]),
  ([$P shift(msk,msf) Q$], [Reusable view shift $always(P wand fupd(msk,msf) Q)$], [@masks]),
  ([$inv(P,ns)$], [Invariant with body $P$ in namespace $ns$], [@access]),
  "Programs and specifications",
  ([$e, v, sigma, S(sigma)$], [Expression, value, state, and state interpretation], [@state]),
  ([$red(e,sigma)$], [Reducibility of $e$ at state $sigma$], [@state]),
  ([$(e,sigma) step (e',sigma',arrow(e)_"f")$], [Thread step with spawned threads $arrow(e)_"f"$], [@fork]),
  ([$(T,sigma) poolstep (T',sigma')$], [Step of a thread pool], [@fork]),
  ([$Phi,Psi,Phi_"f"$], [Postconditions, including the child postcondition], [@fork]),
  ([$bigast_(i in I) P_i$], [Finite separating product, with unit $emp$], [@fork]),
  ([$q=(msk,e,Phi)$], [Mask, expression and postcondition], [@transformer]),
  ([$F(X)(q)$], [One-step condition with residual judgments in $X$], [@transformer]),
  ([$wp_msk e post(Phi)$], [Partial weakest precondition, $nu F$], [@transformer]),
  ([$twp_msk e post(Phi)$], [Total weakest precondition, $mu F$], [@transformer]),
  ([$bothwp_msk e post(Phi)$], [Either $wp$ or $twp$ throughout one rule], [@rules]),
  ([$triple(P,e,Phi,msk)$], [Hoare triple $always (P wand wp_msk e post(Phi))$], [@callback]),
  ([$init(bothwp,e,sigma,phi)$], [Initialization premise for safety or termination], [@adequacy]),
  ([$K[e]$], [Evaluation context filled by $e$], [@rules]),
  "Recursive specifications and atomicity",
  ([$B, G^* (B)$], [Proposed contracts and their proof closure], [@closure]),
  ([$wp_msk^hyps e post(Phi)$], [Open weakest precondition under $hyps$], [@hypotheses]),
  ([$au(x. med alpha,y. med beta,Q,msk,f: msf)$], [Abortable atomic update], [@updates]),
  ([$atomic(x. med alpha,e,y. med beta med bar.v med ret thin r,D)$], [Atomic triple reserving $D$ for the implementation], [@triples]),
  ([$atomic(x. med alpha,e,y. med beta med bar.v med ret thin r,msk,inner: msf)$], [Atomic triple running at $msk$ with inner mask $msf$], [@triples]),
)

#v(6pt)
An omitted mask on $wp$, $twp$ or an ordinary triple stands for $top$. A single mask on an atomic triple follows Iris @linear[§3.2].
