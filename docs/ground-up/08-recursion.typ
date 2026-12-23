#import "layout.typ": *
#import "symbols.typ": *

= Recursive specifications and open proofs <recursion>
#let bind = logic("bind")
#let xs = $arrow(x)$

== Tail calls and the limits of direct coinduction <tail>

Suppose the worker's job did nothing but make a tail call. At each input $x$ and in every state, its only step takes $f(x)$ to $f(x')$, leaving the state unchanged and spawning no threads. Suppose every call carries the same proposed precondition and postcondition. Once we justify that one step, we land right back at an instance of the specification we set out to prove.

This is direct coinduction. Recall that $F(X)$ describes what a program must do now when we may rely on $X$ for its successors. Collect the proposed call specifications into a family $B$. Since the only successor is another call with the same contract, we have $B <= F(B)$ and can apply the coinduction rule.
$ B <= F(B) quad ==> quad B <= nu F $
What we obtain is a partial correctness theorem. Nothing stops the procedure from calling itself forever.

Now add a single arithmetic operation. Take a job with access to a private cell, writing $P$ for ownership of the cell and $H$ for a persistent assumption, and propose the following specification.
$ H sep P tack.r wp job(n) post(y. med pure(y=n) sep P) $
On input $n+1$, the first step leaves us with $1+job(n)$. We have an entry specification for $job(n)$, yet the machine is now running a larger expression, and the result we owe the caller is $n+1$. The residual has no entry in $B$.

We could try to enlarge $B$ by hand to include the addition. In a worker that calls the job, we would then have to list the comparison, both branches of the worker, and the code that invokes the callback. A fork would force us to add the entry points of every child thread. Nearly all of those intermediate obligations are routine consequences of the specifications we already have.

Coinduction up to closure lets us derive these consequences as we go. Write $G^* (B)$ for the closure of $B$ under a collection $G$ of proof rules. Subject to a check on the rules themselves, which we will make precise in @soundness, we can replace the first principle below with the second.
$ B <= F(B) &quad ==> quad B <= nu F, \
  B <= F(G^* (B)) &quad ==> quad G^* (B) <= nu F. $
Every entry still owes a one-step justification. What changes is where we may look for the residuals of *every* possible step. We can now justify them anywhere in $G^* (B)$.

== Entry specifications and proof closure <closure>

A procedure may carry several specifications, perhaps because different clients call it with different resources. Let $i$ range over all proposed specifications, spanning every choice of procedure, argument, and logical parameter. Each $i$ determines a precondition $P_i$ and a query $q_i=(msk_i,e_i,Phi_i)$. For a given query $q$, any matching precondition suffices, so we take their join $B(q)$ in @fig-closure, with $fls$ when no entry matches. This is the existential image of the preconditions along $i mapsto q_i$, as described in @indexed, chosen for the equivalence below.
$ B <= X quad <==> quad forall i. med P_i tack.r X(q_i). $
Packaging the entries into $B$ lets us reason about all pending specifications at once while still checking each procedure separately.

#formal(<fig-closure>)[Closing the entry specifications under proof rules. At a query $q=(msk,e,Phi)$, $K$ ranges over evaluation contexts. The last equality uses the inclusion of closed proofs in $G$.][
  *Entries and evaluation contexts*
  $ B(q) eqdef ⋁_(q_i=q) P_i $
  $ bind(X)(q) eqdef &exists K,a,Psi. med pure(e=K[a]) and (X(msk,a,Psi) sep \
    &quad (forall v. med Psi(v) wand X(msk,K[v],Phi))) $
  *Closure of the rules*
  $ G(X)(q) &eqdef (nu F)(q) or fupd(msk) X(q) or bind(X)(q) or F(X)(q), \
    G^* (B) &eqdef mu X. med B or G(X) $
  *Compatibility and discharge*
  $ forall Y. quad G(Y) <= Y quad ==> quad G(Y and F(Y)) <= F(Y) $
  #infer($B <= F(G^* (B))$, $G^* (B) = nu F$)
]

The figure summarizes the full setup, including the condition on the rules and the discharge theorem of @soundness. For the addition in $1+job(n)$, the key rule is sequencing. The assertion $bind(X)(q)$ splits the resources between a computation $a$ in the hole of an evaluation context $K$ and a continuation for the rest of $K[a]$, with both parts agreeing on an intermediate postcondition $Psi$. As in @rules, $K$ must both lift steps out of the hole and reflect steps of the whole expression back into the hole.

Take $K[a]=1+a$ and $Psi(y)=pure(y=n) sep P$. The entry for $job(n)$ justifies the computation in the hole using $H sep P$. The continuation starts with no private cell at all. When it receives $Psi(y)$, it learns that $y=n$ and gets the cell back, so it can justify the arithmetic step and return $n+1$ with $P$. The proof uses the cell twice in sequence and never needs two copies of it.

The operator $G$ allows four ways to extend a derivation. We may use a closed proof in $nu F$, perform a same-mask update, apply the sequencing rule, or justify one unfolding of $F$. All four rules are monotone in the family $X$ of available judgments. In particular, the antecedent of the wand in the sequencing rule is the chosen postcondition $Psi(v)$, and quantifying over $Psi$ keeps that negative occurrence independent of $X$.

The *proof closure* $C=G^* (B)$ is the least family containing $B$ and closed under $G$. We have $B <= C$ and $G(C) <= C$, so the step rule gives $F(C) <= C$. The converse $C <= F(C)$ fails in general. We have made no check yet on the entries we put into $B$. Suppose we enter $tru$ as the precondition of a stuck instruction in the pure machine of @pure-programs. Its entry puts $tru$ into $C$, whereas the step clause of $F$ demands $fls$. To conclude safety we still have to check each entry against $F(C)$.

== Open weakest preconditions <hypotheses>

While verifying a procedure body, we want to treat a pending call in much the same way as a call to a verified library. Fix the world and let $hyps$ collect the pending specifications still waiting to be discharged. The *open weakest precondition* is the proof closure evaluated at a query.
$ wp_msk^hyps e post(Phi) eqdef G^* (hyps)(msk,e,Phi). $
The superscript records the hypotheses of the proof. The machine semantics, the state interpretation, and the closed judgment $wp$ itself are all independent of $hyps$.

The first disjunct of $G$ makes every closed proof immediately available in an open one. When no hypotheses are pending, the entry family is $bot$, the constantly false assertion. Its discharge premise $bot <= F(G^* (bot))$ is vacuous, so the coinduction theorem we will prove in @soundness yields the second law below.
$ wp_msk e post(Phi) &tack.r wp_msk^hyps e post(Phi), \
  wp_msk^bot e post(Phi) &both wp_msk e post(Phi). $
We omit the superscript in the empty case. The implementation uses the closed judgment directly when no hypotheses are pending and proves its equivalence to the empty closure.

Return, sequencing, and changes of postcondition are already available while hypotheses remain pending. Taking the identity evaluation context in the sequencing rule and placing a return in the continuation gives the following consequence rule.
$ wp_msk^hyps e post(Phi) sep (forall v. med Phi(v) wand Psi(v))
    tack.r wp_msk^hyps e post(Psi). $
Rules like this let us compose pending calls without inspecting their next steps. The stuck instruction in @closure explains why we cannot unfold an arbitrary open judgment.

== Passing a recursive callback to a library <traversal>

Because every closed proof embeds into an open one, it is tempting to assume that a theorem about closed programs can also be used unchanged inside a recursive proof. A library that accepts a callback shows where that reasoning breaks down.

Consider a tree copier that delegates the work of copying a node's children to a separately verified traversal. A tree $t=node(xs)$ contains a finite list $xs$ of subtrees. Its copier takes a single step into the following traversal.
$ (copy(t),sigma) step (mapop(copy,xs),sigma,[]). $
Here $mapop$ calls its first argument on each child and builds a node from the results. The implementer of the traversal can prove a theorem for any callback $f$ that computes a mathematical function $g$ and returns a resource $R$ to its caller.

Suppose the traversal theorem asks for the closed callback specification on the left below. While verifying $copy$, however, we have only the open specification on the right, with $f=copy$ and $g$ the identity.
$ &(always forall x. med R wand wp f(x) post(y. med pure(y=g(x)) sep R)) \
  &quad tack.r always forall x. med R wand wp^hyps f(x) post(y. med pure(y=g(x)) sep R). $
Here we have omitted the full mask. The entailment runs from closed to open, yet the callback specification sits in a negative position as a premise of the traversal theorem, so we would need the entailment in the opposite direction. To supply the closed premise directly, we would have to finish verifying $copy$ before we could use the traversal inside its proof.

The library avoids this circularity by quantifying over $hyps$ in the *whole theorem*. For every $hyps,f,g,R,xs$, it proves the specification below.
$ &(always forall x. med R wand wp^hyps f(x) post(y. med pure(y=g(x)) sep R)) sep R \
  &quad tack.r wp^hyps mapop(f,xs) post(t. med pure(t=node(upright("map")(g,xs))) sep R). $
Here $mapop$ denotes the program being verified, while $upright("map")$ in the postcondition denotes ordinary list mapping. On an empty list, the traversal returns an empty node and the original $R$. On a nonempty list, it reuses the boxed contract for every child, passing the single resource $R$ from one call to the next.

To apply this theorem to the copier, let $B$ contain the proposed entry for $copy$ at every input tree. Since $B <= G^* (B)$, the entry rule gives the open judgment below.
$ R tack.r wp^B copy(t) post(y. med pure(y=t) sep R). $
After wand introduction and generalization over $t$, the proof has no resource assumptions, so we can introduce the box. That supplies the callback premise at $hyps=B$, while we still hold $R$ to start the traversal. Mapping the identity over $xs$ gives back $xs$, so the traversal returns the original tree and the resource, just as the body of $copy$ requires.

The author of the traversal library never needs to know which recursive procedures a client might choose to verify together. In Lean, a single implicit parameter determines $hyps$ at both occurrences of $wp$.

== Coinduction up to proof closure <soundness>

The traversal proof uses the pending contract for $copy$ to verify the very body from which we plan to derive that contract. Two checks make this argument sound. For each group of procedures we must establish $B <= F(G^* (B))$. Once for the logic as a whole, we must show that its proof rules preserve the ability to meet a one-step obligation.

Sequencing shows what a proof rule needs from its premises. Fix a family $Y$ closed under $G$. If the hole already holds a value, the continuation has to justify the next observation of the whole expression immediately. For that we need $F(Y)$. If the hole takes a step, we can wait and reattach the continuation to the residual. Here we need $Y$. The meet $Y and F(Y)$ makes both available. We ask that applying $G$ to this meet justify the next observation of the conclusion, with residuals in $Y$.
$ forall Y. quad G(Y) <= Y quad ==> quad G(Y and F(Y)) <= F(Y) $
At a value, the observation requires the postcondition up to an update. At a non-value, it requires a possible step and an account of every transition. We can check this condition one rule at a time. A family closed under a pointwise join of rules is closed under each rule separately, and the resulting bounds on the conclusions give the desired bound on their join.

#theorem[Coinduction up to proof closure][
  Let $F$ and $G$ be monotone endomaps of a complete lattice. Suppose the pair satisfies the compatibility condition in @fig-closure. For any $B$, put $C=mu X. med B or G(X)$. If $B <= F(C)$, then $C <= nu F$. For the four rules in @fig-closure we have $C=nu F$.
]
#proof To apply coinduction to $C$, we need $C <= F(C)$. Put $D=C and F(C)$. We prove $C <= D$ by induction on the least fixed point defining $C$, for which it suffices to show the bound below.
$ B or G(D) <= C and F(C). $
For the first bound, $D <= C$ gives $B or G(D) <= B or G(C) = C$ by monotonicity. For the second, the entries satisfy $B <= F(C)$ by hypothesis, and since $G(C) <= C$, the condition on the rules gives $G(D) <= F(C)$ as well. This completes the induction. We can now project $C <= F(C)$ and conclude $C <= nu F$ by coinduction. In @fig-closure, the first disjunct of $G$ gives the reverse inequality $nu F <= C$, so $C = nu F$. #qed

It remains to verify this condition for the four rules in @fig-closure.

*Closed proofs, steps, and updates.* For the first rule, closure gives $nu F <= Y$, whence $nu F=F(nu F) <= F(Y)$ by monotonicity of $F$. The step rule follows directly from $Y and F(Y) <= Y$ by monotonicity of $F$. For the update rule, project $F(Y)$ under the update. At a value, we compose this update with the one that establishes the postcondition. At a non-value, we frame the state interpretation into the update and compose it with the opening update in the step clause.

*The sequencing rule.* Here the two projections of the meet serve different purposes. Assume $bind(Y) <= Y$ and write $D=Y and F(Y)$. Choosing the witnesses in $bind(D)$ gives us the following resources for $K[a]$.
$ D(msk,a,Psi) sep L, quad
  L eqdef forall v. med Psi(v) wand D(msk,K[v],Phi). $
We must establish $F(Y)(msk,K[a],Phi)$.

If the hole contains a value $v$, the second projection of $D(msk,v,Psi)$ gives $fupd(msk) Psi(v)$. Framing $L$ into this update lets us apply the continuation at $v$, whose second projection supplies $F(Y)(msk,K[v],Phi)$, into which we can absorb the update. The value in the hole has taken no physical step, so the continuation itself must justify the next observation of the whole expression.

If $a$ is a non-value, so is $K[a]$, and this time the step comes from the hole. We use the second projection of $D(msk,a,Psi)$ with the supplied state interpretation and lift a possible step through $K$ to prove reducibility. To cover every transition, consider an arbitrary step of $K[a]$. Reflection gives a step of $a$ to some $a'$ with the same new state and child threads as the original step, leaving $K[a']$ as the residual of the whole expression.

After the return update the step clause for $a$ gives us $Y(msk,a',Psi)$. Carrying $L$ through both updates and taking the first projection in each of its results produces the assertion below.
$ Y(msk,a',Psi) sep (forall v. med Psi(v) wand Y(msk,K[v],Phi)). $
This is an instance of $bind(Y)$ for $K[a']$, hence of $Y$ by closure. The new state interpretation and the children's judgments pass through unchanged. Only the main residual receives the continuation, which is why the continuation may own linear resources. #qed

== Discharging mutually recursive specifications <groups>

With @soundness in hand, we can discharge groups of mutually recursive procedures, even when their argument types differ. Suppose each entry $f_i$ takes a unique step to $b_i$ in every state, leaving the state unchanged and creating no threads. For simplicity, take the same mask $msk$ throughout the group. A convenient proof obligation for each body, quantified over $hyps$ and $i$, is the following.
$ (always forall j. med P_j wand wp_msk^hyps f_j post(Phi_j)) sep P_i
     tack.r wp_msk^hyps b_i post(Phi_i). $
The boxed assumption lets the body call any member of the group whenever it can supply that member's precondition. It may also pass that contract to a library such as the traversal above.

Instantiate $hyps$ with the family $B$ of entries. As in the copier proof, we can derive the boxed assumption from the entry rule alone, leaving the body with only $P_i$. The unique call step from $f_i$ to $b_i$ now yields the one-step obligation below.
$ P_i tack.r F(G^* (B))(q_i). $
By the equivalence in @closure, collecting these obligations gives $B <= F(G^* (B))$. By @soundness, we can discharge the whole group and obtain $P_i tack.r wp_msk f_i post(Phi_i)$ for every $i$. Logical updates may precede or follow the call step, though an update alone supplies no transition for a non-value.

This pattern immediately closes the tree copier of @traversal. There is a single procedure, its call step reaches $mapop(copy,xs)$, and we already verified that body under $hyps=B$, so discharge delivers the closed specification for $copy$. At the same time, @soundness establishes the empty-environment law of @hypotheses, confirming that setting $hyps=bot$ in the traversal theorem recovers its closed-program form.

#theorem[Conservativity][
  For the rules of @fig-closure, $G^* (B)=nu F$ if and only if $B <= nu F$.
]
#proof One direction follows from $B <= G^* (B)$. In the other, suppose $B <= nu F$. Unfolding the closed judgment and including closed proofs in the closure gives the chain below.
$ B <= nu F = F(nu F) <= F(G^* (B)). $
The theorem of @soundness now gives equality. #qed

Thus a collection of already verified procedures contributes no new judgments to the closure. We can verify the strongly connected components of a call graph one at a time, provided the libraries used at each stage accept the callbacks in scope, and the resulting closed theorem makes no reference to a table of pending specifications. We will rely on this same open-proof discipline when we turn to the reentrant worker.

The endlessly repeating tail call of @tail passes the entry check too. Extending the conclusion from $nu F$ to $mu F$ would require a separate argument for well-founded descent.

== The rule condition and weak respectfulness <respectfulness>

The condition of @soundness is a form of respectfulness, a notion that arose in work on bisimulation @sang. Ordinary compatibility of $G$ with $F$ requires $G(F(X)) <= F(G(X))$ @up, while the program verification theorem of Moore and colleagues @byco[Thm. 1], stated for powersets, assumes $G(F(X)) <= F(G^* (X))$. Either hypothesis implies our closed-family condition. For any $G$-closed family $Y$, we have $Y and F(Y) <= F(Y)$, $G(Y) <= Y$, and $G^* (Y) = Y$. Under ordinary compatibility, monotonicity gives
$ G(Y and F(Y)) <= G(F(Y)) <= F(G(Y)) <= F(Y). $
Under the second hypothesis, the same calculation takes the form
$ G(Y and F(Y)) <= G(F(Y)) <= F(G^* (Y)) = F(Y). $

A more precise comparison is possible with the Paco library. Parameterized coinduction @paco makes hypotheses available to support modular proofs, and its generalization @gpaco incorporates closure under proof rules. In the library, the weak respectfulness condition `wrespectful1` @gpacode for a monotone $G$ has the following form, with inclusion of predicates written as our order.
$ X <= Y, quad X <= F(Y) quad ==> quad G(X) <= F(G^* (Y)) $
Paco's `rclo1` allows a rule to be applied to any subfamily of the closure, which for a monotone rule produces precisely $G^* (Y)=mu Z. med Y or G(Z)$. The term _weak compatibility_ in the paper @gpaco[Def. 3.11] refers to a different condition.

#prop[Two forms of the rule condition][
  For monotone $F$ and $G$, weak respectfulness as displayed above is equivalent to the condition on closed families in @soundness.
]
#proof Given weak respectfulness, let $Y$ be $G$-closed and take $X=Y and F(Y)$. Then $X <= Y$ and $X <= F(Y)$, so $G^* (Y)=Y$ gives the required bound $G(Y and F(Y)) <= F(Y)$. Conversely, put $C=G^* (Y)$. The two premises give $X <= Y <= C$ and $X <= F(Y) <= F(C)$, so $X <= C and F(C)$. By monotonicity and the closed-family condition at $C$, we obtain $G(X) <= G(C and F(C)) <= F(C)$. #qed

The closed-family formulation pays off in the sequencing proof. Once we have accounted for the masks, the continuation's linear resources, and all the new threads, $bind(Y) <= Y$ lets us reattach the continuation to the residual without unfolding it. We can now put that continuation to work in the reentrant job, where the caller really does hold a private cell.
