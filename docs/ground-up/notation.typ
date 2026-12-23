#import "layout.typ": *
#import "symbols.typ": *

#heading(numbering: none)[Appendix A. Notation] <notation>

// Section references in the article are live links. A local extract can
// also be typeset with no surrounding section counters.
#let notation(..entries) = context {
  let sections = (:)
  for h in query(heading.where(level: 2)) {
    let n = numbering("1.1", ..counter(heading).at(h.location()))
    sections.insert(n, h.location())
  }
  let cells = ()
  for entry in entries.pos() {
    if type(entry) == str {
      cells.push(table.cell(colspan: 3, inset: (top: 9pt, bottom: 4pt),
        emph(entry)))
    } else {
      let (term, meaning, sect) = entry
      let target = sections.at(sect, default: none)
      cells += (term, meaning, if target == none { sect } else { link(target,sect) })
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
  ([$M, a, b, c, eps$], [Algebra, elements and unit], "3.1"),
  ([$a dot b, Valid(a), abs(a)$], [Composition, validity and core], "3.1"),
  ([$a incl b$], [Extension, $exists c. b=a dot c$], "3.1"),
  ([$a leadsto B, a leadsto b$], [Frame-preserving update into a set or to a single element], "3.1"),
  ([$ex(x), ag(x)$], [Exclusive and agreement elements], "3.1"),
  ([$auth a, frag b$], [Authority and fragment], "3.1"),
  ([$K fmap M$], [Finite partial maps], "3.1"),
  ([$ghost(a,gamma)$], [Ownership at ghost name $gamma$], "3.2"),
  ([$ell mapsto v, ell mapsto_q v$], [Full and fractional heap ownership], "10.1"),
  "Assertions and entailment",
  ([$A, iProp_Sigma$], [Assertion space for signature $Sigma$], "4.3"),
  ([$P tack.r Q, P both Q$], [Entailment and mutual entailment], "5.1"),
  ([$tack.r P, r ⊨ P$], [$emp tack.r P$ and satisfaction at a valid resource], "5.1"),
  ([$pure(phi), emp, tru, fls$], [Pure assertion, unit, truth and falsity], "5.1"),
  ([$P and Q, P or Q, P => Q$], [Additive connectives], "5.1"),
  ([$P sep Q, P wand Q$], [Separating conjunction and implication], "5.1"),
  ([$Own(a), always P$], [Global ownership and reusable assertion], "5.1"),
  ([$upd P$], [Basic update], "5.1"),
  ([$mu F, nu F$], [Least and greatest fixed points], "5.1"),
  ([$A^Gamma, X <= Y$], [Families and pointwise entailment], "5.2"),
  ([$exists_f, f^*, forall_f$], [Left adjoint, substitution, right adjoint], "5.2"),
  "Representations",
  ([$Op, Arg(o), emit_D$], [Operations, argument positions and resource interpretation at $D$], "4.3"),
  ([$C_Sigma, U_Sigma, R_Sigma$], [Codes, user resources and full resources], "4.3"),
  ([$j_!, j^*$], [Extension and restriction of assertions along a resource embedding], "4.4"),
  ([$den(c)$], [Denotation of code $c$], "5.3"),
  ([$codec(P,c)$], [Reusable conversion between $P$ and $den(c)$], "5.4"),
  ([$store(P,H)$], [$H tack.r exists c. codec(P,c)$], "5.4"),
  ([$gamma saved P$], [Receipt naming $P$ at $gamma$], "5.5"),
)

#pagebreak(weak: true)
#notation(
  "Invariants and updates",
  ([$iota, ns, ns^arrow.t$], [Invariant name, namespace and set of names in the namespace], "7.1"),
  ([$msk, msf, top, emptyset$], [Masks, full mask and empty mask], "7.1"),
  ([$en(msk), dis(iota)$], [Enabled and disabled tokens], "7.1"),
  ([$tableauth(t), handle(iota,c)$], [Table authority and receipt for an entry], "7.1"),
  ([$W, pool(msk)$], [World satisfaction alone and with the tokens for $msk$], "7.1"),
  ([$fupd(msk,msf) P, fupd(msk) P$], [Fancy update from $msk$ to $msf$, or from $msk$ to itself], "7.2"),
  ([$P shift(msk,msf) Q$], [Reusable view shift $always(P wand fupd(msk,msf) Q)$], "7.2"),
  ([$inv(P,ns)$], [Invariant with body $P$ in namespace $ns$], "7.3"),
  "Programs and specifications",
  ([$e, v, sigma, S(sigma)$], [Expression, value, state and its interpretation], "6.2"),
  ([$red(e,sigma)$], [Reducibility of expression $e$ at $sigma$], "6.2"),
  ([$(e,sigma) step (e',sigma',arrow(e)_"f")$], [Thread step with spawned list $arrow(e)_"f"$], "6.3"),
  ([$(T,sigma) poolstep (T',sigma')$], [Step of a thread pool], "6.3"),
  ([$Phi,Psi,Phi_"f"$], [Postconditions, including that for children], "6.3"),
  ([$bigast_(i in I) P_i$], [Finite separating product, with unit $emp$], "6.3"),
  ([$q=(msk,e,Phi)$], [A query to a program judgment], "6.4"),
  ([$F(X)(q)$], [One physical observation with residual $X$], "6.4"),
  ([$wp_msk e {Phi}$], [Partial weakest precondition, $nu F$], "6.4"),
  ([$twp_msk e {Phi}$], [Total weakest precondition, $mu F$], "6.4"),
  ([$triple(P,e,Phi,msk)$], [Single-use contract $P wand wp_msk e {Phi}$], "2.2"),
  ([$K[e]$], [Evaluation context filled by $e$], "6.5"),
  "Recursive specifications and atomicity",
  ([$B, sat(B)$], [Entry specifications and their closure], "8.2"),
  ([$J_hyps (msk,e,Phi)$], [Program judgment under hypotheses $hyps$], "8.4"),
  ([$au(x. alpha,y. beta,Q,msk,f: msf)$], [Abortable atomic update], "9.2"),
  ([$atomic(x. alpha,e,y. beta,msk,inner: msf)$], [Logically atomic triple returning $y$], "9.3"),
)

#v(6pt)
An omitted program mask denotes $top$. In §9 the single-mask convention of #link("https://iris-project.org/pdfs/2023-oopsla-diaframe2-final.pdf#page=15")[Mulder and Krebbers (2023)] is used only for comparison with Iris.
