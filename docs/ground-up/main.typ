#import "layout.typ": *
#import "symbols.typ": *
#show: format

#front(draft: false)[
  Higher-order state and recursive procedures create two circularities. A resource may name a predicate on resources, while a proof may rely on the contract it seeks to establish. We present Noel, a concurrent separation logic formalized in Lean that resolves these circularities independently, without step indices or a later modality.

  An invariant stores a formula. Its clients reason about an assertion that may also depend on evidence kept in a persistent handle. We prove that an assertion admits such a representation without supporting resources if and only if some formula denotes it exactly. Unrestricted naming of assertions fails in this model. For exactly representable assertions, two receipts bearing the same name immediately imply equality of the assertions.

  The greatest and least fixed points of one operational transformer give partial and total weakest preconditions. We prove thread-pool safety for both and strong termination for the total judgment. For partial correctness we use mutually dependent contracts as hypotheses and discharge them together by coinduction. We verify a reentrant job slot and a logically atomic compare-and-swap loop.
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
