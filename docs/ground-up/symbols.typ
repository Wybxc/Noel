// Shared mathematical notation. Most names simply reproduce the printed Iris forms.
#let msk = $cal(E)$
#let msf = $cal(F)$
#let msg = $cal(G)$
#let hyps = $cal(H)$
#let sign = $Sigma$
#let ns = $cal(N)$
#let rest = $msk without ns^arrow.t$
#let Valid = $overline(cal(V))$
#let eps = $epsilon$
#let incl = $≼$
#let leadsto = $↝$
#let sep = math.class("binary", $∗$)
#let bigast = math.limits(math.op(text(1.40em, baseline: 0.07em, $∗$)))
#let wand = math.class("relation", $#math.class("normal", $−$)#h(-0.125em)#math.class("normal", $∗$)$)
#let both = math.class("relation", $⊣#h(-0.09em)⊢$)
#let eqdef = math.class("relation", $≜$)
#let always = math.class("normal", $square.stroked.small$)
#let pure(p) = $⌜#p⌝$
#let den(c) = $⟦#c⟧$
#let emp = math.upright("emp")
#let tru = math.upright("True")
#let fls = math.upright("False")
#let Own = math.upright("Own")
#let auth = math.class("normal", $circle.filled.small$)
#let frag = math.class("normal", $circle.stroked.small$)
#let namebox(a, g, dashed: false) = {
  let edge = if dashed { (thickness: 0.055em, dash: (0.22em, 0.14em)) } else { 0.055em }
  let body = box(inset: (x: 0.14em, y: 0.095em), stroke: edge, $#a$)
  math.attach(body, tr: g)
}
#let ghost(a, g) = namebox(a, g, dashed: true)
#let inv(p, n) = namebox(p, n)
#let wp = math.op("wp")
#let twp = math.op("twp")
#let red = math.upright("red")
#let step = math.class("relation", math.attach($arrow.r$, br: $"t"$))
#let poolstep = math.class("relation", math.attach($arrow.r$, br: $"tp"$))
#let triple(p, e, q, ..m) = {
  let post = $\{#q\}$
  $\{#p\} thin #e thin #math.attach(post, br: m.pos().at(0, default: none))$
}

// In the journal article a vertical stroke distinguishes a unary update
// from a binary view shift. Only the basic update has a dot.
#let barred = $bar.v#h(-0.205em)⇛$
#let upd = math.class("normal", math.dot(barred))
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
#let codec = math.upright("Codec")
#let store = math.upright("Storable")
#let saved = math.upright("saved")
#let sat = math.upright("sat")
#let AU = math.upright("AU")
#let AT = math.upright("AT")
#let pool = math.upright("pool")
#let iProp = math.upright("iProp")
#let Res = math.upright("Res")
#let Val = math.upright("Val")
#let Expr = math.upright("Expr")
#let State = math.upright("State")
#let ag = math.upright("ag")
#let Agree = math.upright("Ag")
#let Ex = math.upright("Ex")
#let Auth = math.upright("Auth")
#let val = math.upright("val")
#let CAS = math.upright("CAS")
