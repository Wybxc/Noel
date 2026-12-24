// Shared mathematical notation. Most names simply reproduce the printed Iris forms.
#let msk = $cal(E)$
#let msf = $cal(F)$
#let msg = $cal(G)$
#let hyps = $cal(H)$
#let ns = $cal(N)$
#let rest = $msk without ns^arrow.t$
#let Valid = $overline(cal(V))$
#let eps = $epsilon$
#let incl = $≼$
#let leadsto = math.class("relation", $⇝$)
#let sep = math.class("binary", $∗$)
#let bigast = math.limits(math.op(text(1.40em, baseline: 0.07em, $∗$)))
#let wand = math.class("relation", $#math.class("normal", $−$)#h(-0.125em)#math.class("normal", $∗$)$)
#let both = math.class("relation", $⊣#h(-0.09em)⊢$)
#let eqdef = math.class("relation", $≜$)
#let always = math.class("normal", $#text(baseline: -0.05em)[$square.stroked.small$]#h(0.065em)$)
#let later = math.class("normal", $#text(size: 0.86em, baseline: 0.015em)[$triangle.stroked.small.r$]#h(0.035em)$)
#let pure(p) = $⌜#p⌝$
#let den(c) = $⟦#c⟧$
// As in the Iris paper, distinguish logical names, resources, and actual code.
#let logic(s) = math.upright(math.sans(s))
#let algebra(s) = smallcaps(text(font: "Libertinus Serif", style: "normal", s))
#let meta(s) = text(font: "Libertinus Serif", style: "italic", s)
#let instr(s) = math.upright(math.mono(s))

#let emp = logic("emp")
#let tru = logic("True")
#let fls = logic("False")
#let Own = logic("Own")
#let auth = math.class("normal", $circle.filled.small$)
#let frag = math.class("normal", $circle.stroked.small$)
#let namebox(a, g, dashed: false) = {
  let edge = if dashed { (thickness: 0.052em, dash: (0.22em, 0.14em)) } else { 0.052em }
  let body = box(inset: (x: 0.23em, y: 0.14em), stroke: edge)[
    #set text(top-edge: "bounds", bottom-edge: "bounds")
    $#a$
  ]
  math.attach(body, tr: $thin #g$)
}
#let ghost(a, g, ra: none) = {
  let payload = if ra == none { a } else { $#a : #ra$ }
  namebox(payload, g, dashed: true)
}
#let inv(p, n) = namebox(p, n)
#let wp = math.op(logic("wp"))
#let twp = math.op(logic("twp"))
// One choice of mode for an entire rule.
#let bothwp = math.op(logic("(t)wp"))
#let red = math.upright("red")
#let step = math.class("relation", math.attach($arrow.r$, br: $logic("t")$))
#let poolstep = math.class("relation", math.attach($arrow.r$, br: $logic("tp")$))
// Give both sides of a program a word space. Masks attach to the closing brace.
#let braces(p) = $\{thin #p thin\}$
#let post(q) = $med #braces(q)$
#let triple(p, e, q, ..m) = {
  let right = math.attach(braces(q), br: m.pos().at(0, default: none))
  $#braces(p) med #e med #right$
}

// In the journal article a vertical stroke distinguishes a unary update
// from a binary view shift. Only the basic update has a dot.
#let barred = $bar.v#h(-0.205em)⇛$
// Centre the dot over the shaft, leaving the arrowhead clear at reading size.
#let upd = math.class("normal", math.attach(
  math.limits(barred, inline: true),
  t: move(dx: -0.115em, text(size: 0.56em, baseline: 0.29em, [$bullet$])),
))
#let fupd(e, ..f) = if f.pos().len() == 0 {
  math.class("normal", math.attach(barred, br: e))
} else {
  math.class("normal", math.attach(barred, tl: e, tr: f.pos().first()))
}
#let shift(e, ..f) = if f.pos().len() == 0 {
  math.class("relation", math.attach($⇛$, br: e))
} else {
  math.class("relation", math.attach($⇛$, tl: e, tr: f.pos().first()))
}
// The internal BI equivalence is a pair of wands. It takes a resource.
#let wandboth = math.class("relation", $#math.class("normal", $∗$)#h(-0.125em)#math.class("normal", $−$)#h(-0.125em)#math.class("normal", $∗$)$)
#let codec(p,c) = $always (#p wandboth den(#c))$
#let store = logic("Storable")
#let init = logic("Init")
// Saved propositions use the double points-to of Higher-Order Ghost State, §4.3.
#let saved = math.class("relation", $⤇$)
// Mulder and Krebbers, §3.2. The two-mask form exposes Noel's inner mask.
#let masks(e, f) = if f == none { e } else { $#e,#f$ }
#let au(pre, post, cont, e, f: none) = {
  let body = $⟨ thin #pre med bar.v med #post ⇛ #cont thin ⟩$
  math.attach(body, br: masks(e,f))
}
#let atomic(pre, e, post, outer, inner: none) = {
  let right = $⟨ thin #post thin ⟩$
  $⟨ thin #pre thin ⟩ med #e med #math.attach(right, br: masks(outer,inner))$
}
#let ret = logic("ret")
// Fixed components of Noel's resource, printed as named ownership (JFP, Fig. 14).
#let en(e) = ghost(e, $gamma_(algebra("En"))$)
#let dis(i) = ghost($\{#i\}$, $gamma_(algebra("Dis"))$)
#let pool(e) = $W sep #en(e)$
#let tableauth(t) = ghost($auth #t$, $gamma_(algebra("Inv"))$)
#let handle(i, c) = ghost($frag [#i mapsto #c]$, $gamma_(algebra("Inv"))$)
#let iProp = logic("iProp")
#let Res = logic("Res")
#let Val = meta("Val")
#let Expr = meta("Expr")
#let State = meta("State")
#let ag = logic("ag")
#let Agree = algebra("Ag")
#let Ex = algebra("Ex")
#let CAS = instr("CAS")

// Names for the operations and predicates of the running examples.
#let unit = instr("unit")
#let node = instr("node")
#let job = instr("job")
#let worker = instr("worker")
#let offer = logic("offer")
#let outcome = logic("outcome")
#let shared = logic("shared")
#let copy = instr("copy")
#let load = instr("load")
#let mapop = instr("map")

#let ex = logic("ex")
#let fmap = math.class("relation", math.attach($⇀$, t: [#text(size: 6.5pt)[fin]]))
#let emit = logic("emit")
#let Arg = meta("Arg")
#let Op = meta("Op")
#let atom = logic("atom")
#let asrt = logic("Assertion")
#let mask = meta("Mask")
#let rawinv = logic("inv")
#let bank = algebra("Bank")
#let core = logic("core")
