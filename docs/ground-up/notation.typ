#import "layout.typ": *
#import "symbols.typ": *

// The appendix and the standalone reference use the same text and type size.
#let rows(name, ..items) = {
  block(above: 9pt, below: 4pt, sticky: true, strong(name))
  table(columns: (1fr, 2.38fr), inset: (x: 2pt, y: 3.7pt),
    align: (left + horizon, left + horizon), stroke: none,
    table.hline(stroke: 0.38pt), ..items.pos(), table.hline(stroke: 0.38pt))
}
#let guide(appendix: true) = [
  #set par(justify: false, first-line-indent: 0pt)
  #let topic(n, name) = heading(level: 2, numbering: none)[#if appendix [A.]#n #h(0.28em) #name]
  #heading(numbering: none, [#if appendix [Appendix A. ]Mathematical notation])
  #topic[1][Resources and assertions]
  We follow Jung et al., #link(iris-pdf)[_Iris from the Ground Up_] (2018). Figure numbers link to the paper. Section numbers refer to this article.

  #rows([Resources #h(1fr) #iris-fig(9)[Iris, Fig. 3] #h(0.6em) #iris-fig(19)[Fig. 6]],
    [$M, a, b, c, eps$], [Resource algebra, elements and unit.],
    [$a dot b, Valid(a), abs(a)$], [Composition, validity and core. In Noel both operations are total. A product may be invalid.],
    [$a incl b$], [Inclusion. There is a $c$ with $b=a dot c$.],
    [$a leadsto B, a leadsto b$], [Frame-preserving update into a set or a singleton. The witness in $B$ can depend on the frame.],
    [$auth a, frag b$], [Authority and fragment. The algebra determines which fragments the authority permits.],
    [$ag(x), ex(x)$], [Agreement and exclusive elements. Only the former can be duplicated.],
    [$Own(a), ghost(a,gamma)$], [Ownership in the global algebra and ownership at a ghost name. A dashed box carries a name.],
    [$ell mapsto v, ell mapsto_q v$], [Full and fractional ownership of a cell. Writing and freeing require full permission.],
  )
  #rows([Assertions #h(1fr) #iris-fig(35)[Iris, Figs. 10–11]],
    [$P,Q,R,H in iProp$], [Assertions. Fixing $Sigma$ gives $A = iProp_Sigma$.],
    [$P tack.r Q, P both Q$], [Entailment and mutual entailment. $tack.r P$ means $emp tack.r P$.],
    [$pure(phi), emp, tru, fls$], [Pure fact, separating unit, truth and falsity. In the concrete affine model $emp = tru$.],
    [$P and Q, P or Q, P => Q$], [Additive connectives. Implication tests extensions. Quantifiers $forall x$ and $exists x$ bind logical variables.],
    [$P sep Q, P wand Q$], [Separating conjunction and implication. The wand accepts additional ownership satisfying $P$.],
    [$always P, bigast_(i in I) P_i$], [Reusable assertion and finite separating product. The empty product is $emp$.],
    [$r ⊨ P$], [A valid resource $r$ satisfies $P$, i.e., $P(r)$.],
  )
  #v(4pt)
  The first arrow below relates resources. The turnstile relates assertions. The dotted arrow acts on one assertion.
  $ a leadsto b quad ==> quad ghost(a,gamma) tack.r upd ghost(b,gamma). $

  #pagebreak()
  #topic[2][Updates and program specifications]
  #rows([Updates #h(1fr) #iris-fig(52)[Iris, Fig. 14] #h(0.6em) #iris-fig(57)[Fig. 15]],
    [$upd P$], [Basic update. Establish $P$ while preserving every compatible external frame.],
    [$msk, msf, top, emptyset$], [Masks of enabled names, the full and empty masks. A missing program mask means $top$.],
    [$iota, ns, ns^arrow.t$], [An invariant name, a namespace and the set of names in the namespace.],
    [$inv(P,ns)$], [Invariant with body $P$. The solid box carries a namespace and hides the particular entry.],
    [$fupd(msk,msf) P, fupd(msk) P$], [Fancy update from $msk$ to $msf$, or from $msk$ back to $msk$. Read masks from left to right.],
    [$P shift(msk,msf) Q$], [Reusable view shift $always(P wand fupd(msk,msf) Q)$. A single-use closing wand omits the box.],
    [$W, S(sigma)$], [World satisfaction for the invariant table and interpretation of physical state $sigma$.],
  )
  #rows([Programs #h(1fr) #iris-fig(45)[Iris, Figs. 12–13] #h(0.6em) #iris-fig(59)[Fig. 17]],
    [$e, v, sigma, K[e]$], [Expression, value, machine state and evaluation context filled by $e$.],
    [$(e,sigma) step (e',sigma',arrow(e)_"f")$], [One thread steps and spawns the list $arrow(e)_"f"$. Write $red(e,sigma)$ when a step exists.],
    [$(T,sigma) poolstep (T',sigma')$], [One pool step. The main thread stays first. New threads are appended.],
    [$Phi,Psi : Val -> A$], [Postconditions. $Phi_"f"$ is for spawned threads. Lower-case $phi$ states a physical return property.],
    [$wp_msk e {Phi}$], [Safety and partial correctness. We also write $wp_msk e {v. Q}$ for $wp_msk e {lambda v. Q}$.],
    [$twp_msk e {Phi}$], [Total correctness. The whole pool must terminate under every schedule.],
    [$triple(P,e,Phi,msk)$], [Single-use triple $P wand wp_msk e {Phi}$.],
  )
  #v(4pt)
  #iris-fig(52)[Iris, Fig. 14] includes a box in the definition of a triple. To recover that reading in Noel, write
  $ always triple(P,e,Phi,msk) eqdef always(P wand wp_msk e {Phi}). $
  To open an invariant with $ns^arrow.t subset.eq msk$, let $msf=rest$. The wand restores the mask when the body is returned.
  $ inv(P,ns) tack.r fupd(msk,msf) (P sep (P wand fupd(msf,msk) emp)). $

  #pagebreak()
  #topic[3][Representations and fixed points]
  #rows([Representing assertions #h(1fr) §§4–5, 7],
    [$Sigma, C_Sigma, c$], [Signature, well-founded formulas and one code.],
    [$U_Sigma, Res, iProp_Sigma$], [User resources, resource constructor adding the invariant store, and semantic assertions.],
    [$den(c) : iProp_Sigma$], [Interpretation. A code $c$ represents $P$ exactly if $den(c) = P$.],
    [$codec(P,c)$], [Reusable wands converting $P$ to $den(c)$ and back. Each direction consumes its input.],
    [$store(P,H)$], [The judgment $H tack.r exists c. codec(P,c)$. Taking $H=emp$ recovers exact representation.],
    [$gamma saved P$], [Saved proposition (#link("https://iris-project.org/pdfs/2016-icfp-iris2-final.pdf#page=11")[Iris 2.0, §4.3]). Noel requires an exact code and gives immediate agreement.],
    [$en(msk), dis(iota)$], [Enabled and disabled tokens (#iris-fig(52)[Iris, Fig. 14]). Superscripts label fixed components of the store.],
    [$pool(msk)$], [World satisfaction with the tokens for $msk$.],
  )
  #rows([Proofs and protocols #h(1fr) §§5–6, 8–9],
    [$A^Gamma, X <= Y, f^*$], [Assertions in context, pointwise entailment and substitution along $f$.],
    [$mu X. F(X), nu X. F(X)$], [Least and greatest fixed points of a monotone map in the same order.],
    [$q=(msk,e,Phi), F(X)(q)$], [Program query and its one-step obligation with residual family $X$.],
    [$wp = nu F, twp = mu F$], [Closed judgments. The optional superscript in $wp^S_msk e {Phi}$ names the state interpretation.],
    [$B, sat(B)$], [Proposed entry specifications and their least closure under admissible rules.],
    [$J_hyps (msk,e,Phi)$], [Program judgment with hypotheses. It is $wp$ when closed and $sat(B)$ under a seed $B$.],
    [$au(x. alpha,y. beta,Q,msk,f: msf)$], [Atomic update. Return $alpha$ to retry or give $beta$ to obtain $Q$. Both restore $msk$.],
    [$atomic(x. alpha,e,y. beta,msk,inner: msf)$], [Logically atomic triple. In general, the right bracket also specifies $ret thin r(x,y)$.],
  )
  #v(4pt)
  In #link("https://iris-project.org/pdfs/2023-oopsla-diaframe2-final.pdf#page=15")[Mulder and Krebbers, §3.2], the inner mask is $emptyset$ and the outer one is the complement of the implementation’s mask.
  $ atomic(arrow(x). alpha,e,v. beta,msk) eqdef forall Phi. au(arrow(x). alpha,v. beta,Phi(v),top without msk) wand wp e {Phi}. $
  Noel uses a judgment with explicit masks. For $r(x,v)=v$ this gives
  $ atomic(x. alpha,e,v. beta,msk,inner: msf) quad "iff" quad forall Phi. au(x. alpha,v. beta,Phi(v),msk,f: msf) tack.r wp_msk e {Phi}. $
]
#show: body => format(body, guide: true)
#guide(appendix: false)
