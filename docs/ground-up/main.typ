#import "layout.typ": *
#import "symbols.typ": *
#show: format

#front(draft: false)[
  Concurrent separation logics such as Iris use step-indexing both to model resources that contain logical assertions and to reason about recursive programs whose specifications depend on one another. We present Noel, a concurrent separation logic formalized in Lean that addresses these two problems independently, without step-indexing or a later modality.

  For higher-order state, Noel stores syntactic representations of assertions. We develop a theory of representation that accounts for both the information in a formula and the logical resources available to interpret it. We show that invariants can protect assertions beyond the expressive power of the formula language, while exact representations support saved propositions with immediate agreement.

  For program verification, we define partial and total weakest preconditions as the greatest and least fixed points of a common operational transformer. To support modular reasoning about recursion, we introduce open weakest preconditions, which allow proofs to use procedure specifications that have yet to be established. For partial correctness, coinduction up to proof closure lets us discharge these assumptions together.

  We establish safety and strong termination theorems for concurrent programs and illustrate the logic by verifying a reentrant job slot and a logically atomic specification for a compare-and-swap loop.
]

#include "01-introduction.typ"

#include "02-resources.typ"

#include "03-formulas.typ"

#include "04-representation.typ"

#include "05-invariants.typ"

#include "06-ghost-state.typ"

#include "07-program-logic.typ"

#include "08-callbacks.typ"

#include "09-recursion.typ"

#include "10-worker.typ"

#include "11-atomicity.typ"

#include "12-discussion.typ"

#pagebreak(weak: true)
#counter(heading).update(0)
#include "notation.typ"

#pagebreak(weak: true)
#include "declarations.typ"

#pagebreak(weak: true)
#include "supporting-proofs.typ"

#pagebreak(weak: true)
#bibliography("references.bib", title: [References], style: "association-for-computing-machinery")
