#import "layout.typ": *
#import "symbols.typ": *

= Recursive specifications and open proofs <recursion>
#let bind = logic("bind")
#let xs = $arrow(x)$

In a proof of mutual recursion we can use a contract before we establish it. Take two procedures $f$ and $g$. Each call takes a unique step into its body, leaving the state unchanged and spawning no children. Propose preconditions $P_f,P_g$ and postconditions $Phi_f,Phi_g$ for the two calls at the full mask. Each instance of a proposed contract is an *entry*. Together the two entries form a *hypothesis environment* $B$.
With those entries available, prove the two body judgments
$ P_f tack.r wp^B b_f post(Phi_f) quad quad P_g tack.r wp^B b_g post(Phi_g). $
The superscript marks an *open* proof. The body $b_f$ may call $g$ using its entry, and $b_g$ may likewise call $f$. Neither proof need precede the other. The entries specify the calls. We still have to verify the bodies.
The call steps turn these two proofs into one-step justifications for the entries. We *discharge* both at once, obtaining
$ P_f tack.r wp f post(Phi_f) quad quad P_g tack.r wp g post(Phi_g). $
These closed theorems no longer depend on $B$. The same reasoning works for an entire family of procedures and arguments.

== Tail calls and the limits of direct coinduction <tail>

A tail call illustrates how little is needed in the simplest case. Let each $f(x)$ take a unique state-preserving step to $f(x')$, with no children. Give every input the same precondition and postcondition. After the step we are back at an entry of $B$.

Regarding $B$ as a family of preconditions, this is exactly the premise of direct coinduction,
$ B <= F(B) quad ==> quad B <= nu F. $
The conclusion gives partial correctness. Nothing stops the procedure from calling itself forever.

Now add one arithmetic operation. Let $P$ denote ownership of a private cell and $H$ a persistent assumption. We propose that the job return its input and restore the cell,
$ H sep P tack.r wp job(n) post(y. med pure(y=n) sep P). $
On input $n+1$, the first step leaves $1+job(n)$. Our entry for $job(n)$ covers the call in the hole. The machine is running a larger expression whose result must be $n+1$. There is no entry for that expression.

We could add the addition to $B$ by hand. In a worker that invokes the job we would also have to list the comparison, both branches, the callback invocation and, for a fork, the entry point of each child. Nearly all these extra entries would follow from the contracts we already have.

Coinduction up to closure lets us derive these consequences as we go. Write $G^* (B)$ for the closure of $B$ under rules $G$. Provided the rules meet the condition of @soundness, we have
$ B <= F(G^* (B)) quad ==> quad G^* (B) <= nu F. $

Every entry still owes a one-step justification. The residuals of each transition may now lie anywhere in the proof closure.

== Entry specifications and proof closure <closure>

#formal(<fig-closure>)[Closing the entry specifications under proof rules. At a query $q=(msk,e,Phi)$, $K$ ranges over evaluation contexts. The last equality uses the inclusion of closed proofs in $G$.][
  *Entries and evaluation contexts*
  $ B(q) eqdef ⋁_(q_i=q) P_i quad quad (B <= X quad <==> quad forall i. med P_i tack.r X(q_i)) $
  $ bind(X)(q) eqdef &exists K,a,Psi. med pure(e=K[a]) and (X(msk,a,Psi) sep \
    &quad (forall v. med Psi(v) wand X(msk,K[v],Phi))) $
  *Closure of the rules*
  $ G(X)(q) &eqdef (nu F)(q) or fupd(msk) X(q) or bind(X)(q) or F(X)(q), \
    G^* (B) &eqdef mu X. med B or G(X) $
  *Compatibility and discharge*
  $ forall Y. quad G(Y) <= Y quad ==> quad G(Y and F(Y)) <= F(Y) $
  #infer($B <= F(G^* (B))$, $G^* (B) = nu F$)
]

A procedure may have several contracts. Let $i$ range over their instances, including the choices of argument and logical parameters. Each $i$ determines a precondition $P_i$ and a query $q_i=(msk_i,e_i,Phi_i)$. At a fixed query any matching precondition suffices. The join in @fig-closure collects these preconditions, giving $fls$ when nothing matches. It is the existential image along $i mapsto q_i$ of @indexed. Hence we can check a bound on the whole group one entry at a time.

The rule for sequencing explains the arithmetic example. In $bind(X)(q)$, an evaluation context $K$ places a computation $a$ inside the expression $K[a]$. The resources split between $a$ and a continuation that accepts its intermediate postcondition $Psi$. As in @rules, the context lifts steps out of a non-value hole and reflects steps of the whole expression back into it.

Take $K[a]=1+a$ and $Psi(y)=pure(y=n) sep P$. The job entry justifies the computation in the hole using $H sep P$. The continuation begins without the private cell. When it receives $Psi(y)$, it learns $y=n$ and gets the cell back. It can then account for the arithmetic and return $n+1$ with $P$. The two computations use the same cell in sequence.

Besides sequencing, $G$ admits closed proofs in $nu F$, same-mask updates and one application of $F$. All four rules are monotone in $X$. For sequencing this is precisely the reason to quantify over $Psi$. The antecedent $Psi(v)$ of the wand can be chosen independently of $X$.

The least family $C=G^* (B)$ containing $B$ and closed under $G$ satisfies $F(C) <= C$. The reverse inclusion can fail. Enter $tru$ as the precondition of a stuck instruction in the pure machine of @pure-programs. Then $C$ admits that instruction although $F(C)$ requires $fls$. An entry can be used in a derivation long before it has earned a place in a safety theorem.

== Open weakest preconditions <hypotheses>

Fix the world and let $hyps$ range over hypothesis environments. An open weakest precondition is the proof closure evaluated at a query,
$ wp_msk^hyps e post(Phi) eqdef G^* (hyps)(msk,e,Phi). $
Changing $hyps$ changes the assumptions available to the proof. The machine, the state interpretation and the meaning of the closed $wp$ all stay fixed.

Every closed proof is available by the first disjunct of $G$. Conversely, the empty environment $bot$ has no entries to check, so discharge by @soundness is immediate. Thus
$ wp_msk e post(Phi) &tack.r wp_msk^hyps e post(Phi), \
  wp_msk^bot e post(Phi) &both wp_msk e post(Phi). $
We omit the superscript for the empty environment.

Even a proof that uses pending entries can return a value, sequence calls and change the postcondition. For example, take the identity evaluation context in the sequencing rule and put a return in its continuation. This gives
$ wp_msk^hyps e post(Phi) sep (forall v. med Phi(v) wand Psi(v))
    tack.r wp_msk^hyps e post(Psi). $
None of these operations unfolds the pending contract. The stuck instruction in @closure shows why such an unfolding would be unsound.

== Passing a recursive callback to a library <traversal>

The direction of the first entailment in @hypotheses matters as soon as a library takes a callback.

A tree copier delegates its children to a separately verified traversal. A tree $t=node(xs)$ contains a finite list $xs$ of subtrees. The copier takes one physical step,
$ (copy(t),sigma) step (mapop(copy,xs),sigma,[]). $
The traversal $mapop$ calls its first argument on each child and builds a node from the results. It works for any callback $f$ that computes a mathematical function $g$ and returns a resource $R$ to its caller.

A library proved for closed callbacks would require the premise on the left below. In the body of $copy$ we have only the right-hand side, with $f=copy$ and $g$ the identity.
$ &(always forall x. med R wand wp f(x) post(y. med pure(y=g(x)) sep R)) \
  &quad tack.r always forall x. med R wand wp^hyps f(x) post(y. med pure(y=g(x)) sep R). $
The callback contract occurs *negatively* in the library theorem. To apply that theorem we would need the reverse entailment. Asking for the closed premise would amount to finishing the proof of $copy$ before using the traversal in that very proof.

The library can quantify over $hyps$ once for the whole theorem. For every $hyps,f,g,R,xs$ it proves
$ &(always forall x. med R wand wp^hyps f(x) post(y. med pure(y=g(x)) sep R)) sep R \
  &quad tack.r wp^hyps mapop(f,xs) post(t. med pure(t=node(upright("map")(g,xs))) sep R). $
Here $mapop$ is the program and $upright("map")$ is mathematical list mapping. On an empty list the traversal returns an empty node and $R$. On a nonempty list it uses the boxed callback contract for each child, passing a single $R$ from one call to the next.

Let $B$ contain the entry for $copy$ at each input tree. The inclusion $B <= G^* (B)$ gives
$ R tack.r wp^B copy(t) post(y. med pure(y=t) sep R). $
After wand introduction and generalization over $t$, there are no resource assumptions in the proof, so the specification can be boxed. Instantiate the traversal at #box[$hyps=B$] and give it that premise together with $R$. Mapping the identity over $xs$ returns $xs$, and the traversal returns the original tree with its resource.

The library need never know whether its callback has already been verified or belongs to a group awaiting discharge. In Lean a single implicit parameter chooses the same environment for both occurrences of $wp$.

== Coinduction up to proof closure <soundness>

The programmer proves $B <= F(G^* (B))$ for each recursive group. The designer of the logic proves once for each rule that it preserves the one-step condition.

Let $Y$ be a family closed under $G$. For a query $q$, the assertion $Y(q)$ says the judgment is available for use. The assertion $F(Y)(q)$ says it meets the one-step condition now with residuals in $Y$. At a value that condition requires establishing the postcondition up to an update, and at a non-value it requires proving reducibility and covering every transition. Their meet $Y and F(Y)$ provides both guarantees on the same resources.

Sequencing explains why the meet is needed. The hole computation always uses $F(Y)$ to make immediate progress or yield its postcondition. The continuation must be ready for either of two uses. If the hole holds a value $v$, the continuation $K[v]$ must satisfy $F(Y)$ immediately. If the hole takes a step, the continuation only needs $Y$ so that we can reassemble $bind(Y)$ around the residual. We therefore require
$ forall Y. quad G(Y) <= Y quad ==> quad G(Y and F(Y)) <= F(Y). $
Restricting the test to $G$-closed families lets a rule use itself to reassemble a residual. It also lets us check rules separately. A family closed under a pointwise join of rules is closed under each one, and the separate conclusions give the bound for the join.

The idea of the proof is that every entry passes the one-step check, and compatibility extends this guarantee to its entire proof closure. Among the derivations in $C=G^* (B)$, the ones that already pass form $C and F(C)$. It suffices to show that these contain the entries and are themselves closed under the rules.

#theorem[Coinduction up to proof closure][
  Let $F$ and $G$ be monotone endomaps of a complete lattice. Suppose the pair satisfies the compatibility condition in @fig-closure. For any $B$, put $C=mu X. med B or G(X)$. If $B <= F(C)$, then $C <= nu F$. For the four rules in @fig-closure we have $C=nu F$.
]
#proof Put $D=C and F(C)$. The premise $B <= F(C)$ gives $B <= D$ since $C$ contains the entries. Monotonicity gives $G(D) <= G(C) <= C$, while compatibility at $C$ gives $G(D) <= F(C)$. Thus $D$ is closed under $G$. Minimality of $C$ forces $C <= D$, hence $C <= F(C)$. Coinduction yields $C <= nu F$. For the four rules in @fig-closure, the first disjunct of $G$ gives $nu F <= G(C) <= C$. #qed

*Closed proofs, steps, and updates.* For closed proofs, closure gives $nu F <= Y$. Monotonicity of $F$ then gives $nu F=F(nu F) <= F(Y)$. The step rule follows directly from $Y and F(Y) <= Y$ and monotonicity of $F$. For an update, project $F(Y)$ under the update. At a value, compose this update with the one establishing the postcondition. At a non-value, frame the state interpretation into the update and compose it with the opening update in the step clause.

*The sequencing rule.* Assume $bind(Y) <= Y$ and write $D=Y and F(Y)$. Choosing witnesses in $bind(D)$ supplies the following resources for $K[a]$.
$ D(msk,a,Psi) sep L, quad
  L eqdef forall v. med Psi(v) wand D(msk,K[v],Phi). $
We need to establish $F(Y)(msk,K[a],Phi)$.

If the hole contains a value $v$, the second projection of $D(msk,v,Psi)$ supplies $fupd(msk) Psi(v)$. Frame $L$ into this update and apply the continuation at $v$. Its second projection yields $F(Y)(msk,K[v],Phi)$ under the update, and the argument for updates above absorbs $fupd(msk)$ into $F(Y)(msk,K[v],Phi)$. Because the hole took no physical step, the continuation itself justifies the one-step condition of the whole expression.

If $a$ is a non-value, then so is $K[a]$, and the physical step comes from the hole. Use the second projection of $D(msk,a,Psi)$ with the supplied state interpretation, and lift a possible step through $K$ to establish reducibility. For an arbitrary transition of $K[a]$, reflection gives a step of $a$ to some $a'$ with the same new state and child threads as the original transition. The residual of the whole expression is $K[a']$.

After the return update, the step clause for $a$ supplies $Y(msk,a',Psi)$. Frame $L$ through both updates and project $Y$ from each result of the continuation to obtain
$ Y(msk,a',Psi) sep (forall v. med Psi(v) wand Y(msk,K[v],Phi)). $
This is an instance of $bind(Y)$ for $K[a']$, hence belongs to $Y$ by closure. The new state interpretation and child judgments pass through unchanged. Only the main residual receives the continuation, so the continuation may own linear resources.

== Discharging mutually recursive specifications <groups>

For a group with different argument types, let $i$ range over all calls to all members. As at the start of @recursion, each $f_i$ takes a unique state-preserving step to $b_i$ without spawning children. Fix a common mask $msk$. A reusable body proof establishes, for every hypothesis environment $hyps$ and index $i$,
$ (always forall j. med P_j wand wp_msk^hyps f_j post(Phi_j)) sep P_i
     tack.r wp_msk^hyps b_i post(Phi_i). $
The boxed premise lets the body call any member of the group whenever it can supply that member's precondition. It can also pass the contract to an independently proved library such as the traversal in @traversal. The library and its caller instantiate their proofs at the same $hyps$.

To discharge the group, instantiate $hyps=B$. The entry inclusion $B <= G^* (B)$ supplies the boxed assumption, leaving $P_i$ for the body. The call transition from $f_i$ to $b_i$ then yields
$ P_i tack.r F(G^* (B))(q_i). $
Collecting these obligations across all $i$ gives $B <= F(G^* (B))$ by the equivalence in @closure, and @soundness discharges every entry to the closed theorem $P_i tack.r wp_msk f_i post(Phi_i)$. Logical updates may occur before or after the call step, though an update alone never supplies a physical transition for a non-value.

For the tree copier in @traversal, the call step reaches $mapop(copy,xs)$. Its proof under $hyps=B$ now gives the closed contract for $copy$. Taking $hyps=bot$ in the traversal theorem recovers its ordinary closed form.

#theorem[Conservativity][
  For the rules of @fig-closure, $G^* (B)=nu F$ if and only if $B <= nu F$.
]
#proof One direction follows from $B <= G^* (B)$. Conversely, if $B <= nu F$, unfolding and inclusion of closed proofs give
$ B <= nu F = F(nu F) <= F(G^* (B)). $
The theorem of @soundness now gives equality. #qed

Already verified procedures therefore add no new judgments. We can verify one strongly connected component of the call graph at a time, provided the libraries it calls accept the callbacks in scope. The endlessly repeating tail call from @tail also passes the check. Discharging a group for total correctness would require a separate termination argument.

== The rule condition and weak respectfulness <respectfulness>

The condition of @soundness is a form of respectfulness, a notion originating in work on bisimulation @sang. Two familiar sufficient conditions help explain our choice. Ordinary compatibility @up and the hypothesis of Moore and colleagues @byco[Thm. 1], translated from powersets to our order, require respectively
$ G(F(X)) <= F(G(X)) quad "and" quad G(F(X)) <= F(G^* (X)). $
Either implies our condition. For a $G$-closed family $Y$ we have $G(Y) <= Y$ and $G^* (Y)=Y$. Thus either bound yields
$ G(Y and F(Y)) <= G(F(Y)) <= F(Y). $

*One layer of rules is too little.* Ordinary compatibility fails for the four rules in @fig-closure. Take a machine with Boolean values, one state interpreted as $emp$, and a single transition $(e,sigma) step (s,sigma,[])$ to a stuck expression $s$. Let $Psi$ accept only true and $Phi$ accept both Booleans. Choose $X$ to be $tru$ at every query $(msk,s,Psi)$ and $fls$ everywhere else. Compatibility quantifies over arbitrary families, even ones that admit stuck code.

At the full mask, the step to $s$ gives $F(X)(top,e,Psi)$ from $emp$, and every value $v$ satisfies $F(X)(top,v,Phi)$ from $emp$ as well. Sequencing with the identity context weakens the postcondition, giving
$ emp tack.r bind(F(X))(top,e,Phi) tack.r G(F(X))(top,e,Phi). $
On the right-hand side, $F(G(X))(top,e,Phi)$ must establish $G(X)(top,s,Phi)$ after the step. Neither $nu F$ nor $F(X)$ can prove reducibility of the stuck expression $s$, and a same-mask update would have to establish $X(top,s,Phi)$, which is false. For sequencing, the hole must use $X$ at $s$ with postcondition $Psi$. Even for an arbitrary context $K$, the continuation at true must therefore establish $X(top,K["true"],Phi)$. This is false for *every* $K$ because $Phi != Psi$. Thus $F(G(X))(top,e,Phi)$ entails $fupd(top) fls$. In the initialized model, adequacy rules out deriving this update from $emp$, since it would certify a false postcondition for a returning value.

*Closing one rule at a time.* The bound with $G^* (X)$ does hold for our four rules together. Put $C=G^* (X)$. Since $F$ is a disjunct of $G$,
$ F(X) <= F(C) <= G(C) <= C. $
Hence $F(X) <= C and F(C)$, and the condition already proved in @soundness gives
$ G(F(X)) <= G(C and F(C)) <= F(C) = F(G^* (X)). $

For sequencing alone the same machine refutes $bind(F(X)) <= F(bind^* (X))$.

Every derivation from $X$ by sequencing alone has postcondition $Psi$. The claim holds for $X$ by construction. At a sequencing rule, the induction hypothesis fixes the hole's postcondition to $Psi$. Because $Psi$ holds unconditionally at true, the continuation there must supply a derivation at the final postcondition. By induction that postcondition is again $Psi$. The residual at $Phi$ is therefore still unavailable, however often we apply the rule.

The condition in @soundness lets us justify sequencing on its own, without relying on the step rule being present in the same collection. @checking gives the Lean proofs of both separations and of the bound for the combined rules.

The Paco library gives a closer comparison. Parameterized coinduction @paco supports modular proofs with hypotheses, and its generalization @gpaco adds rule closure. Weak respectfulness `wrespectful1` @gpacode for monotone $G$, with inclusion written as our order, reads
$ X <= Y, quad X <= F(Y) quad ==> quad G(X) <= F(G^* (Y)). $
Paco's `rclo1` applies a rule to any subfamily of the closure, yielding $G^* (Y) = mu Z. med Y or G(Z)$ for monotone $G$. The term _weak compatibility_ in @gpaco[Def. 3.11] denotes a different condition.

#prop[Two forms of the rule condition][
  For monotone $F$ and $G$, weak respectfulness as displayed above is equivalent to the condition on closed families in @soundness.
]
#proof Given weak respectfulness, let $Y$ be $G$-closed and take $X = Y and F(Y)$. Then $X <= Y$ and $X <= F(Y)$, so $G^* (Y) = Y$ gives the required bound $G(Y and F(Y)) <= F(Y)$. Conversely, put $C = G^* (Y)$. The two premises give $X <= Y <= C$ and $X <= F(Y) <= F(C)$, so $X <= C and F(C)$. By monotonicity and the closed-family condition at $C$, we obtain $G(X) <= G(C and F(C)) <= F(C)$. #qed
