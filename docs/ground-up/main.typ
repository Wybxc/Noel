#import "layout.typ": *
#import "symbols.typ": *
#show: format

#front(draft: false)[
  A logic for higher-order state must explain how resources can refer to assertions that are themselves predicates on resources. A logic for recursive programs must explain when a proof may rely on the very specification it aims to establish. Noel is a concurrent separation logic that addresses these two problems separately, without step indices or a later modality.

  For storage, we construct discrete resource algebras parameterized by well-founded formulas. An invariant can present its clients with a semantic assertion by retaining a persistent conversion between that assertion and the denotation of a stored formula. We prove that a conversion requiring no resources exists exactly when some formula denotes the assertion.

  For recursion, we derive a rule for partial correctness by coinduction. The programmer specifies the entry points of the procedures. Closing these specifications under proof rules accounts for the intermediate expressions and lets a higher-order library use a callback contract while its proof is still in progress.

  We obtain partial and total weakest preconditions as the greatest and least fixed points of one operational transformer and prove adequacy for thread pools. In Lean we use both storage and recursive reasoning to verify a reentrant job slot. We also derive a logically atomic specification for a compare-and-swap loop.
]

#include "01-introduction.typ"

#include "02-tour.typ"

#include "03-ghost-state.typ"

#include "04-formulas.typ"

#include "05-base-logic.typ"

#include "06-program-logic.typ"

#include "07-invariants.typ"

#include "08-recursion.typ"

#include "09-atomicity.typ"

#include "10-linking.typ"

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
