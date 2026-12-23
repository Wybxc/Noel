#import "layout.typ": *
#import "symbols.typ": *
#import "notation.typ": guide
#show: format

#v(4mm)
#label-line[Working draft  /  Concurrent separation logic]
#text(size: 32pt, weight: "bold")[Noel from the Ground Up]
#v(4pt)
#text(size: 15pt, fill: accent)[Representations for higher-order state, fixed points for recursion]
#v(8pt)
#hairline()
#v(4pt)

*Abstract.* Two workers race to claim a closure. The winner needs a private resource whose specification is hidden by another library. The closure can call a worker again. A proof must relate two independently hidden assertions and justify a cycle of calls. We use this example to construct a higher-order concurrent separation logic without step-indexed assertions.

Noel lets a resource refer to a well-founded formula. A persistent conversion between the formula and a semantic assertion can draw on resources available at installation. We characterize what can be installed without that support. Once the assertion space exists, one monotone operator yields safety and strong termination by its greatest and least fixed points. A second, inductively generated closure makes recursive safety proofs modular. We prove the compatibility condition that permits these local assumptions to be discharged. An abortable atomic update illustrates a different use of a greatest fixed point.

#v(3pt)
#block(fill: light, inset: (x: 10pt, y: 8pt), width: 100%)[
  #set text(size: 10.4pt)
  *In this draft.* The guide is followed by the introduction, the running example and the chapter on logical atomicity. Section numbers follow the full plan. Sections 3–8 and 10–11 are in preparation. The source links refer to #edition().
]
#v(3pt)
#block[
  #set text(size: 10.7pt)
  #set par(leading: 0.40em, spacing: 0.43em)
  #show outline.entry: set text(fill: ink)
  #outline(title: none, depth: 1, indent: 0pt)
]

#pagebreak(weak: true)
#block[
  #show heading: it => none
  #heading(numbering: none)[Mathematical notation]
]
#guide()

#pagebreak(weak: true)
#include "01-introduction.typ"

#pagebreak(weak: true)
#include "02-tour.typ"

#pagebreak(weak: true)
#counter(heading).update(8)
#include "09-atomicity.typ"

#pagebreak(weak: true)
#bibliography("references.bib", title: [References], style: "ieee")
