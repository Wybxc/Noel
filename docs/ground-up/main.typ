#import "layout.typ": *
#import "symbols.typ": *
#show: format

#front(draft: false)[
  Higher-order state and recursive procedures give rise to two kinds of circularity. A resource may need to name an assertion that is itself a predicate on resources, while a proof may rely on the very contract it aims to establish. We address the two problems independently in Noel, a concurrent separation logic formalized in Lean without step indices or a later modality.

  We parameterize discrete resource algebras by well-founded formulas. An invariant presents a semantic assertion to its clients through a persistent conversion between that assertion and the denotation of a stored formula. We prove that an assertion admits such a conversion without supporting resources if and only if some formula denotes it exactly.

  The greatest and least fixed points of one operational transformer give partial and total weakest preconditions, both adequate for thread pools. For partial correctness we derive a coinductive rule for mutually dependent contracts. We verify a reentrant job slot and derive a logically atomic specification for a compare-and-swap loop.
]

#include "01-introduction.typ"

#include "02-tour.typ"

#include "03-ghost-state.typ"

#include "04-formulas.typ"

#include "05-base-logic.typ"

#include "06-program-logic.typ"

#include "07-invariants.typ"

#include "08-recursion.typ"

#include "09-linking.typ"

#include "10-atomicity.typ"

#include "11-discussion.typ"

#pagebreak(weak: true)
#counter(heading).update(0)
#include "notation.typ"

#pagebreak(weak: true)
#include "declarations.typ"

#pagebreak(weak: true)
#include "supporting-proofs.typ"

#pagebreak(weak: true)
#bibliography("references.bib", title: [References], style: "association-for-computing-machinery")
