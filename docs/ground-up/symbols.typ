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
#let emp = math.upright("emp")
#let tru = math.upright("True")
#let fls = math.upright("False")
#let Own = math.upright("Own")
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
#let ghost(a, g) = namebox(a, g, dashed: true)
#let inv(p, n) = namebox(p, n)
#let wp = math.op("wp")
#let twp = math.op("twp")
#let red = math.upright("red")
#let step = math.class("relation", math.attach($arrow.r$, br: $"t"$))
#let poolstep = math.class("relation", math.attach($arrow.r$, br: $"tp"$))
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
#let codec = math.upright("Codec")
#let store = math.upright("Storable")
// Saved propositions use the double points-to of Higher-Order Ghost State, §4.3.
#let saved = math.class("relation", $⤇$)
#let sat = math.upright("sat")
// Mulder and Krebbers, §3.2. The two-mask form exposes Noel's inner mask.
#let masks(e, f) = if f == none { e } else { $#e,#f$ }
#let au(pre, post, cont, e, f: none) = {
  let body = $⟨ #pre med bar.v med #post ⇛ #cont ⟩$
  math.attach(body, br: masks(e,f))
}
#let atomic(pre, e, post, outer, inner: none) = {
  let right = $⟨ #post ⟩$
  $⟨ #pre ⟩ thin #e thin #math.attach(right, br: masks(outer,inner))$
}
#let ret = math.upright("ret")
// Fixed components of Noel's resource, printed as named ownership (JFP, Fig. 14).
#let en(e) = ghost(e, $gamma_"En"$)
#let dis(i) = ghost($\{#i\}$, $gamma_"Dis"$)
#let pool(e) = $W sep #en(e)$
#let tableauth(t) = ghost($auth #t$, $gamma_"Inv"$)
#let handle(i, c) = ghost($frag [#i arrow.l #c]$, $gamma_"Inv"$)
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

// Names for the operations and predicates of the running examples.
#let unit = math.upright("unit")
#let node = math.upright("node")
#let job = math.upright("job")
#let worker = math.upright("worker")
#let grant = math.upright("grant")
#let offer = math.upright("offer")
#let outcome = math.upright("outcome")
#let shared = math.upright("shared")
#let row = math.upright("row")
#let copy = math.upright("copy")
#let load = math.upright("load")
#let mapop = math.upright("map")
#let agree = math.upright("agree")
#let rep = math.upright("rep")
#let claim = math.upright("claim")
#let guard = math.upright("guard")
#let jh = $J_hyps$
#let maps = math.class("relation", $↦$)

#let ex = math.upright("ex")
#let dom = math.upright("dom")
#let fmap = math.class("relation", math.attach($⇀$, t: [#text(size: 6.5pt)[fin]]))
#let put = math.upright("put")
#let get = math.upright("get")
#let emit = math.upright("emit")
#let Arg = math.upright("Arg")
#let Op = math.upright("Op")
#let atom = math.upright("atom")
#let keeps = math.upright("keep")
#let pred = math.upright("Pred")
#let asrt = math.upright("Assertion")
#let mask = math.upright("Mask")
#let rawinv = math.upright("inv")
#let bank = math.upright("Bank")
#let core = math.upright("core")
#let init = math.upright("Init")
#let allwp = math.upright("All")
#let ctx = math.upright("Ctx")
