#import "layout.typ": *
#import "symbols.typ": *
#show: format

#front(draft: false)[
  We construct a concurrent separation logic with higher-order ghost state and recursive specifications using discrete resources and ordinary predicates. Two circularities require different treatments. A resource that refers to a logical assertion contains a well-founded formula. We characterize when a conversion between formula and assertion can be established with no supporting resource. A proof that uses its own specification is checked against a single physical step and a closure of admissible rules. We give a compatibility criterion for closing such proofs. The least and greatest fixed points of the same step operator yield total and partial correctness. A reentrant job slot illustrates how clients combine these constructions. A separate fixed point accounts for abortable atomic updates.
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
#bibliography("references.bib", title: [References], style: "association-for-computing-machinery")
