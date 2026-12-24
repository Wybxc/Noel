// Compile with --font-path fonts. The serif and math faces ship with Typst.
#let title = "Noel from the Ground Up"
#let subtitle = "A later-free concurrent separation logic for higher-order state and recursion"
#let format(body) = {
  set document(title: title,
    description: subtitle + ".",
    keywords: ("separation logic", "higher-order ghost state", "fixed points", "Lean", "Noel"))
  set page(paper: "iso-b5", margin: (x: 67pt, top: 61pt, bottom: 59pt),
    header-ascent: 15pt, header: context {
      let n = counter(page).get().first()
      let number = counter(page).display("1")
      let marks = query(heading.where(level: 1)).filter(x => x.location().page() <= n)
      let running = if n == 1 { [] } else if calc.odd(n) or marks.len() == 0 { [#title] } else { marks.last().body }
      set text(size: 10pt)
      grid(columns: (1fr,auto,1fr),
        if calc.even(n) { number }, emph(running), if calc.odd(n) { align(right,number) })
    })
  set text(font: "Libertinus Serif", size: 10.5pt, lang: "en", kerning: true)
  set par(justify: true, first-line-indent: 1.2em, leading: 0.55em, spacing: 0.55em)
  set enum(indent: 1em, body-indent: 0.5em)
  set list(indent: 1em, body-indent: 0.5em)
  set heading(numbering: "1.1")
  show heading: set text(font: "Libertinus Serif", weight: "regular")
  show heading.where(level: 1): set text(size: 11.8pt, weight: "bold")
  show heading.where(level: 1): set align(center)
  show heading.where(level: 1): set block(above: 1.48em, below: 0.82em)
  show heading.where(level: 2): set text(size: 11.2pt, style: "italic", weight: "bold")
  show heading.where(level: 2): set align(center)
  show heading.where(level: 2): set block(above: 1.24em, below: 0.7em)
  show heading.where(level: 3): set text(size: 10.5pt, style: "italic")
  // CMU lacks the turnstile and angle brackets in the Lean listing.
  show raw: set text(font: ("CMU Typewriter Text", "New Computer Modern Math"), size: 9.4pt)
  show raw: it => {
    // Keep symbols borrowed from the math face on the 525-unit typewriter grid.
    show regex("[⊢⟨⟩]"): glyph => box(width: 0.525em, align(center, glyph))
    it
  }
  show raw.where(block: true): it => block(above: 0.92em, below: 0.92em, inset: (left: 2.2em), it)
  show math.equation: set text(font: "New Computer Modern Math", size: 0.96em)
  show math.equation.where(block: true): set block(breakable: false, above: 0.78em, below: 0.78em)
  show figure.caption: set text(size: 9.8pt)
  set figure(supplement: [Fig.], gap: 1.13em)
  show figure: set block(above: 1.1em, below: 1.1em)
  set figure.caption(separator: [. ])
  show bibliography: set text(size: 9.5pt)
  body
}
#let appendix(body) = {
  show raw: set text(size: 10.5pt)
  set heading(numbering: "A.1", supplement: [Appendix])
  show heading.where(level: 1): it => context [
    Appendix #counter(heading).display("A"). #it.body
  ]
  body
}
#let front(abstract, draft: false) = {
  align(center)[
    #text(size: 20pt,style: "italic")[#title]
    #v(8pt)
    #text(size: 12.2pt,style: "italic")[#subtitle]
    #if draft {
      v(8pt)
      text(size: 9.7pt)[Working draft]
    }
  ]
  v(9pt)
  block(width: 100%, stroke: (top: 0.44pt, bottom: 0.44pt), inset: (y: 9pt),
    above: 2pt, below: 13pt)[
      #align(center)[*Abstract*]
      #v(6pt)
      #set text(size: 9.6pt)
      #set par(first-line-indent: 1.2em, leading: 0.49em)
      #abstract
    ]
}
#let statement(kind, name, body) = {
  let count = counter("result-" + kind)
  count.step()
  block(width: 100%, breakable: false, above: 1.14em, below: 0.94em)[
    *#kind #context count.display().* (#name) #emph(body)
  ]
}
#let theorem(name, body) = statement("Theorem", name, body)
#let lemma(name, body) = statement("Lemma", name, body)
#let prop(name, body) = statement("Proposition", name, body)
#let proof = [_Proof._#h(0.15em)]
#let qed = [#h(1fr)#box(text(size: 8pt)[$square.stroked$])]
// Float the labelled figure as a whole. With figure(placement: top), a
// reference can target the source paragraph, even on the preceding page.
#let top-figure(target, caption, body) = place(top + center, float: true, clearance: 1.1em)[
  #figure(body, kind: image, caption: caption)#target
]
#let listing(code) = box(align(left, raw(code.text, block: false)))
#let program(target, code, caption) = top-figure(target, caption, listing(code))
#let formal(target, caption, body) = top-figure(target, caption,
  block(width: 100%, breakable: false, above: 0pt, below: 0pt)[
    #set align(center)
    #set par(first-line-indent: 0pt, justify: false)
    #show math.equation.where(block: true): set block(above: 0.92em, below: 0.92em)
    #body
  ],
)
// A derivation has the same math size above and below its rule.
#let display(eq) = math.equation(block: true, eq.body)
// A page break between grid rows would detach the conclusion from its premises.
#let infer(premises, conclusion) = block(breakable: false,
  grid(
    columns: (auto,), align: center,
    inset: (x: 0.33em, y: 0.38em),
    display(premises), grid.hline(stroke: 0.45pt), display(conclusion),
  ),
)
#let rule-tag(name, parens: true) = [
  #box(smallcaps(if parens { "(" + name + ")" } else { name }))#label("rule-" + name)
]
#let rule-name(name) = box(link(label("rule-" + name.text), smallcaps(name)))
// Short rules share a line. Keep the name with its derivation.
#let law-row(..cells) = grid(
  columns: (auto,) * cells.pos().len(), align: center + top,
  column-gutter: 2.05em,
  ..cells.pos().map(c => stack(
    dir: ttb, spacing: 0.40em,
    align(center, rule-tag(c.first(), parens: false)),
    if c.len() == 2 { display(c.at(1)) } else { infer(c.at(1), c.at(2)) },
  )),
)
#let named-rules(..rules) = grid(
  columns: (auto, auto), align: (center + horizon, right + horizon),
  column-gutter: 2.15em, row-gutter: 1.24em,
  ..rules.pos().map(row => {
    if type(row) == content { return (grid.cell(colspan: 2, align: center, row),) }
    (
      if row.len() == 2 { display(row.at(1)) } else { infer(row.at(1), row.at(2)) },
      rule-tag(row.first()),
    )
  }).flatten(),
)
