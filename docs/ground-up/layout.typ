// No external packages or system fonts are needed.
#let ink = rgb("#142a36")
#let accent = rgb("#086764")
#let dim = rgb("#405768")
#let hair = rgb("#bdced0")
#let light = rgb("#f2f7f6")
#let title = "Noel from the Ground Up"
#let revision = "bd186f9d5c9b8dbdfbcaf2fe842316b2a069330e"
#let project = "https://github.com/Wybxc/Noel/"
#let repo = project + "blob/" + revision + "/"
#let iris-pdf = "https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf"
#let tag(body) = text(fill: accent, size: 8.6pt, weight: "bold", tracking: 0.07em, upper(body))
#let hairline() = line(length: 100%, stroke: 0.48pt + hair)
#let label-line(body) = block(above: 0pt, below: 6pt, sticky: true, tag(body))
#let edition() = link(project + "tree/" + revision)[Noel #raw(revision.slice(0, 7))]
#let source(file, body) = link(repo + file, body)
#let iris-fig(page, body) = link(iris-pdf + "#page=" + str(page), body)
#let format(body, guide: false) = {
  set document(title: if guide { title + " — Notation" } else { title },
    description: "Representations for higher-order state and fixed points for recursion in a later-free concurrent separation logic.",
    keywords: ("separation logic", "higher-order ghost state", "fixed points", "Lean", "Noel"))
  set page(paper: "a4", margin: (x: 25mm, top: 23mm, bottom: 22mm),
    header: context {
      let n = counter(page).get().first()
      if n > 1 or guide {
        set text(size: 9.5pt, fill: dim)
        let marks = query(heading.where(level: 1)).filter(x => x.location().page() <= n)
        let running = if guide or marks.len() == 0 { [Mathematical notation] } else { marks.last().body }
        grid(columns: (auto, 1fr), [#emph(title)], align(right, running))
        v(3.5pt)
        hairline()
      }
    },
    footer: context {
      set text(size: 9pt, fill: dim)
      hairline()
      v(3pt)
      grid(columns: (1fr, auto), edition(), text(weight: "bold", counter(page).display("1")))
    })
  set text(font: "Libertinus Serif", size: 11.5pt, fill: ink, lang: "en", kerning: true)
  set par(justify: true, leading: 0.62em, spacing: 0.83em)
  set enum(indent: 0pt, body-indent: 0.55em)
  set list(indent: 0pt, body-indent: 0.55em)
  set heading(numbering: "1.1")
  show heading: set text(font: "Libertinus Serif", fill: ink)
  show heading.where(level: 1): set text(size: 22pt)
  show heading.where(level: 1): set block(above: 0pt, below: 12pt)
  show heading.where(level: 2): set text(size: 15pt, fill: accent)
  show heading.where(level: 2): set block(above: 1.2em, below: 0.55em)
  show heading.where(level: 3): set text(size: 12pt)
  show link: set text(fill: accent)
  show raw: set text(font: "DejaVu Sans Mono", size: 0.83em, fill: ink)
  show raw.where(block: true): set block(fill: light, width: 100%, inset: 8pt)
  show math.equation: set text(font: "New Computer Modern Math", size: 0.96em)
  show math.equation.where(block: true): set block(above: 0.70em, below: 0.70em)
  body
}

#let statement(kind, title, body) = block(
  width: 100%, breakable: false, inset: (left: 11pt, y: 3pt),
  stroke: (left: 1.35pt + accent), above: 10pt, below: 10pt,
  [#text(weight: "bold", fill: accent)[#kind (#title).] #body]
)
#let theorem(name, body) = statement([Theorem], name, body)
#let lemma(name, body) = statement([Lemma], name, body)
#let prop(name, body) = statement([Proposition], name, body)
#let proof = [#emph[Proof.]#h(0.15em)]
#let qed = [#h(1fr)#box(text(fill: accent, size: 9pt)[$square.stroked$])]
#let part(name) = label-line(name)
#let compact(body) = {
  set text(size: 10.7pt)
  set par(leading: 0.53em, justify: false, spacing: 0.63em)
  body
}
