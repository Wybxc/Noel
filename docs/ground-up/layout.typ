// No external packages or system fonts are needed.
#let title = "Noel from the Ground Up"
#let revision = "bd186f9d5c9b8dbdfbcaf2fe842316b2a069330e"
#let project = "https://github.com/Wybxc/Noel/"
#let repo = project + "blob/" + revision + "/"
#let iris-pdf = "https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf"
#let edition() = link(project + "tree/" + revision)[Noel #raw(revision.slice(0, 7))]
#let source(file, body) = link(repo + file, body)
#let iris-fig(page, body) = link(iris-pdf + "#page=" + str(page), body)
#let format(body, guide: false) = {
  set document(title: if guide { title + " — Notation" } else { title },
    description: "Representations for higher-order state and fixed points for recursion in a later-free concurrent separation logic.",
    keywords: ("separation logic", "higher-order ghost state", "fixed points", "Lean", "Noel"))
  set page(paper: "iso-b5", margin: (x: 67pt, top: 61pt, bottom: 59pt),
    header-ascent: 15pt, header: context {
      let n = counter(page).get().first()
      let number = counter(page).display("1")
      let marks = query(heading.where(level: 1)).filter(x => x.location().page() <= n)
      let running = if guide { [Mathematical notation] } else if n == 1 { [] } else if calc.odd(n) or marks.len() == 0 { [#title] } else { marks.last().body }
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
  show raw: set text(font: "DejaVu Sans Mono", size: 8.2pt)
  show raw.where(block: true): it => block(above: 0.92em, below: 0.92em, inset: (left: 2.2em), it)
  show math.equation: set text(font: "New Computer Modern Math", size: 0.96em)
  show math.equation.where(block: true): set block(above: 0.78em, below: 0.78em)
  show figure: set text(size: 9.8pt)
  set figure(supplement: [Fig.], gap: 0.83em)
  show figure: set block(above: 1.1em, below: 1.1em)
  set figure.caption(separator: [. ])
  show bibliography: set text(size: 9.5pt)
  show bibliography: set par(leading: 0.46em, spacing: 3pt)
  body
}
#let front(abstract, draft: false) = {
  align(center)[
    #text(size: 20pt,style: "italic")[#title]
    #v(8pt)
    #text(size: 12.2pt,style: "italic")[Representations for higher-order state and fixed points for recursion]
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
      #set par(first-line-indent: 0pt, leading: 0.49em)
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
#let program(code, caption) = figure(
  box(align(left, raw(code.text, block: false))), kind: image, caption: caption)
#let compact(body) = {
  set text(size: 9.2pt)
  set par(leading: 0.44em, justify: false, spacing: 0.45em, first-line-indent: 0pt)
  body
}
