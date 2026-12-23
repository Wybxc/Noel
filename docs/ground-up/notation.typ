#import "layout.typ": *
#import "symbols.typ": *

// Compile this file on its own, or import guide in main.typ.
#let guide-title(n, name, lead) = {
  let prefix = if n == [1] { "A.1" } else if n == [2] { "A.2" } else { "A.3" }
  heading(level: 2, numbering: none)[#prefix #h(0.36em) #name]
  lead
}
#let rows(name, ..items) = {
  block(above: 7pt, below: 3pt, sticky: true, text(size: 9.8pt, weight: "bold", name))
  table(columns: (0.96fr, 2.36fr), inset: (x: 2pt, y: 3.7pt),
    align: (left + horizon, left + horizon),
    stroke: none,
    table.hline(stroke: 0.37pt), ..items.pos(), table.hline(stroke: 0.37pt))
}
#let guide() = compact[
  #heading(numbering: none)[Appendix A. Mathematical notation]
  #guide-title[1][Resources and assertions][
    Read the left column as mathematical notation. The right gives its meaning in Noel.
    The starting point is Jung et al., #link(iris-pdf)[_Iris from the Ground Up_] (JFP, 2018).
    The references to figures link to the paper. The definitions follow #edition().
  ]

  #rows([Resources #h(1fr) #iris-fig(9)[Iris, Fig. 3] #h(0.6em) #iris-fig(19)[Fig. 6]],
    [$M, a, b, c, eps$], [A discrete unital resource algebra, its elements and unit. A frame is a resource composed with the resource under consideration.],
    [$a dot b, Valid(a), abs(a)$], [Composition, validity and core. Noel uses a total core. Composing two resources always gives an element, possibly an invalid one.],
    [$a incl b$], [Inclusion. Some $c$ satisfies $b = a dot c$. The larger element is on the right.],
    [$a leadsto B, a leadsto b$], [Frame-preserving update into a set, or its singleton case. The witness in $B$ may depend on the frame.],
    [$auth a, frag b$], [Authority and fragment. The compatibility condition is specific to the algebra. In a heap, a fragment gives a local claim about the authoritative map.],
    [$ag(x), "ex"(x)$], [An agreement element and an exclusive element. Agreement can be duplicated. Two copies of the same exclusive element conflict.],
    [$Own(a), ghost(a,gamma)$], [Ownership of a resource in the entire model, or of a named resource at $gamma$. The *dashed* box has a ghost name as superscript.],
    [$ell mapsto v, ell mapsto_q v$], [A full heap cell or a share $q$ of it. Writing or freeing requires full permission. The heap name is usually implicit.],
  )

  #rows([Assertions #h(1fr) #iris-fig(35)[Iris, Figs. 10–11]],
    [$P,Q,R,H in iProp$], [Semantic assertions. With a signature $Sigma$ fixed, the assertion space is also written $A = iProp_Sigma$.],
    [$P tack.r Q, P both Q$], [Entailment and mutual entailment. Write $tack.r P$ for $emp tack.r P$. Extensionality identifies mutually entailing assertions.],
    [$pure(phi), emp, tru, fls$], [A lifted proposition, the separating unit, truth and falsity. In the concrete affine model $emp = tru$.],
    [$P and Q, P or Q, P => Q$], [Additive connectives. Implication tests extensions of the current resource. Quantifiers $forall x$ and $exists x$ bind logical variables.],
    [$P sep Q, P wand Q$], [Separating conjunction and separating implication. The latter accepts an additional resource satisfying $P$.],
    [$always P, bigast_(i in I) P_i$], [A reusable assertion, and finite separating conjunction with empty product $emp$. An iterated product over a list counts repeated occurrences.],
    [$r ⊨ P$], [A valid resource $r$ satisfies $P$. Semantically this means $P(r)$. This judgment is distinct from entailment between assertions.],
  )
  #v(5pt)
  *Reading a box.* In $ghost(a,gamma) sep inv(P,ns)$ the first box names a piece of ghost state.
  The second is a public handle for a shared invariant. Possessing the handle gives a rule for obtaining $P$ temporarily.

  *Reading an update.* In the judgment below, $leadsto$ relates resources, $tack.r$ relates assertions and $upd$ acts on one assertion. Duplicating $a$ would require an additional algebraic law.
  $ a leadsto b quad ==> quad ghost(a,gamma) tack.r upd ghost(b,gamma). $

  #pagebreak()
  #guide-title[2][Updates and program specifications][
    The same masks occur in an invariant access, the step of a program and its postcondition.
    Read the masks from left to right. A single subscript means that the two masks coincide.
  ]

  #rows([Updates #h(1fr) #iris-fig(52)[Iris, Fig. 14] #h(0.6em) #iris-fig(57)[Fig. 15]],
    [$upd P$], [Basic update. It must establish $P$ while preserving any compatible external frame. The dot distinguishes it from a masked update.],
    [$msk, msf, top, emptyset$], [Masks of enabled invariant names, the full mask and the empty mask. A missing program mask means $top$.],
    [$iota, ns, ns^arrow.t$], [An invariant name, a namespace and the set of names in it. Membership $iota in ns^arrow.t$ is written `i ∈ nclose N` in Lean.],
    [$inv(P,ns)$], [A *solid* box names a shared invariant with semantic body $P$. Its superscript specifies a namespace. The particular row is hidden.],
    [$fupd(msk,msf) P, fupd(msk) P$], [Fancy update. Trade mask $msk$ for $msf$ while obtaining $P$, or start and finish with $msk$. Lean spells the first form `|={E,F}=> P`.],
    [$P shift(msk,msf) Q$], [A reusable view shift in the sense of Fig. 14, $always(P wand fupd(msk,msf) Q)$. A single-use closing wand has no surrounding box.],
    [$W, S(sigma)$], [World satisfaction for the invariant table and the state interpretation for the physical state. A caller with mask $msk$ supplies the pool for that mask.],
  )

  #rows([Programs #h(1fr) #iris-fig(45)[Iris, Figs. 12–13] #h(0.6em) #iris-fig(59)[Fig. 17]],
    [$e, v, sigma, K[e]$], [Expression, value, machine state and evaluation context filled by $e$. A value used as an expression denotes its embedding.],
    [$(e,sigma) step (e',sigma',arrow(e)_"f")$], [One thread steps, leaving a residual, a new state and a list of spawned expressions. $red(e,sigma)$ means that a step exists.],
    [$(T,sigma) poolstep (T',sigma')$], [One thread in the pool takes a step. It stays in place and its children are appended. The first thread is the main thread.],
    [$Phi,Psi : Val -> A$], [Logical postconditions. $Phi_"f"$ is the postcondition for forked threads. A lower-case $phi$ often states a physical return property.],
    [$wp_msk e {Phi}$], [Safety and partial correctness. The forms $wp_msk e {v. Q}$ and $wp_msk e {lambda v. Q}$ mean the same thing.],
    [$twp_msk e {Phi}$], [Total weakest precondition. This further requires termination of the whole pool under every schedule.],
    [$triple(P,e,Phi,msk)$], [A single-use contract, $P wand wp_msk e {Phi}$. Carol writes `{ P } e @ E { v => Φ v }` and prefixes a total triple with `TOTAL`.],
  )

  *A convention that affects proofs.* #iris-fig(52)[Figure 14] of the Iris article includes a box in the definition of a triple. To recover that reading here, write
  $ always triple(P,e,Phi,msk) eqdef always(P wand wp_msk e {Phi}). $
  One copy of the boxed contract suffices for two calls. Each invocation still consumes its own precondition. In contrast, `P ={E,F}=∗ Q` in Lean is the single-use wand $P wand fupd(msk,msf) Q$.

  *Reading an access.* Read the mask on the left of each arrow as the input to that update. The first arrow removes a namespace. The wand returns its contents and restores the mask.
  $ inv(P,ns) tack.r fupd(msk,rest) (P sep (P wand fupd(rest,msk) emp)) quad (ns^arrow.t subset.eq msk). $

  #pagebreak()
  #guide-title[3][Representations and fixed points][
    Section numbers refer to _Noel from the Ground Up_. We use the conventions of the cited papers.
  ]

  #rows([Representing assertions #h(1fr) §§4–5, 7],
    [$Sigma, C_Sigma, c$], [Signature, type of well-founded formulas and formula code.],
    [$U_Sigma, Res, iProp_Sigma$], [User resources instantiated at $C_Sigma$, the full resource algebra including the invariant table, and assertions on its valid elements.],
    [$den(c) : iProp_Sigma$], [Interpretation. Exact representation means $exists c. den(c) = P$.],
    [$codec(P,c)$], [A persistent pair of separating implications that convert between $P$ and $den(c)$. Applying a conversion consumes the corresponding input.],
    [$store(P,H)$], [The judgment $H tack.r exists c. codec(P,c)$. Empty support $H=emp$ recovers exact representation. Installation also needs the initial contents.],
    [$gamma saved P$], [Saving $P$ (#link("https://iris-project.org/pdfs/2016-icfp-iris2-final.pdf#page=11")[Iris 2.0, §4.3]) requires an exact code in Noel. Receipts at one name agree immediately. They do not give $P$.],
    [$en(msk), dis(iota)$], [Enabled tokens for a mask and a disabled token for one name (#iris-fig(52)[Iris, Fig. 14]). The superscripts label fixed components of the store.],
    [$pool(msk)$], [World satisfaction together with the enabled tokens. A fancy update consumes this pair and returns the pair for the outgoing mask.],
  )

  #rows([Proofs and protocols #h(1fr) §§5–6, 8–9],
    [$A^Gamma, X <= Y$], [A family of assertions in context $Gamma$. Order is pointwise entailment. $f^*$ denotes substitution along $f$.],
    [$mu X. F(X), nu X. F(X)$], [Least and greatest fixed points of a monotone map. The order is the same in both expressions.],
    [$q=(msk,e,Phi), F(X)(q)$], [A query and the one-step obligation with residual family $X$. The state interpretation and the fork postcondition are fixed parameters.],
    [$wp = nu F, twp = mu F$], [Closed judgments. In $wp^S_msk e {Phi}$ the optional superscript $S$ names the state interpretation, as in Iris.],
    [$B, sat(B)$], [The family of proposed entry specifications and the least family containing them and closed under the admissible rules.],
    [$J_hyps (msk,e,Phi)$], [Safety judgment under hypotheses $hyps$. It is $wp$ when closed and $sat(B)$ under a seed $B$. Both sides of a callback rule use the same $hyps$.],
    [$au(x. alpha,y. beta,Q,msk,f: msf)$], [An atomic update. Open from $msk$ to $msf$, obtaining $alpha$. Give it back to retry, or supply $beta$ for a chosen $y$ to obtain $Q$. Both paths restore $msk$.],
    [$atomic(x. alpha,e,y. beta,msk,inner: msf)$], [A logically atomic triple. The implementation uses the update to meet the caller’s postcondition. In the general form the right bracket also specifies $ret thin r(x,y)$.],
  )

  *One mask in Iris, two in Noel.* In #link("https://iris-project.org/pdfs/2023-oopsla-diaframe2-final.pdf#page=15")[Mulder and Krebbers, §3.2], the update’s inner mask is $emptyset$. A triple names the mask reserved by the implementation. Its update uses the complement.
  $ atomic(arrow(x). alpha,e,v. beta,msk) eqdef forall Phi. au(arrow(x). alpha,v. beta,Phi(v),top without msk) wand wp e {Phi}. $
  In Noel (§9), the triple and the update share the same pair of masks. The $wp$ runs at the outer one. For the special case where the output is the return value, the rule reads
  $ atomic(x. alpha,e,v. beta,msk,inner: msf) quad "iff" quad forall Phi. au(x. alpha,v. beta,Phi(v),msk,f: msf) tack.r wp_msk e {Phi}. $
  The triple is a judgment in Noel. The atomic update is an assertion in both logics.
]
#show: body => format(body, guide: true)
#guide()
