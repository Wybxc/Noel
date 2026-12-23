#import "layout.typ": *
#import "symbols.typ": *

= Recursive specifications and open proofs <recursion>
#let bind = logic("bind")
#let xs = $arrow(x)$

== The limits of direct coinduction <tail>

Consider a procedure whose only instruction is a tail call. In every state $f(x)$ takes one step to $f(x')$, leaving the state unchanged and spawning no threads. Suppose every call has the same proposed precondition and postcondition. Once we have justified the step, we are back at an instance of the very specification we set out to prove.

This argument is an instance of coinduction. Recall that $F(X)$ describes what a program must do now if we may rely on $X$ for its successors. If $B$ collects our proposed specifications for the calls, the tail call establishes the premise of the following rule.
$ B <= F(B) quad ==> quad B <= nu F $ The result is a partial correctness theorem. Indeed, the procedure can keep calling itself forever.

Even a single addition complicates the proof. For a job with access to a private cell, let $P$ denote ownership of the cell and $H$ a persistent assumption. We propose the following specification.
$ H sep P tack.r wp job(n) post(y. med pure(y=n) sep P) $
At input $n+1$ the first step leaves us with $1+job(n)$. We have a specification for $job(n)$, but the machine is running a different expression, and the result we owe the caller is $n+1$. The family of entry specifications alone no longer suffices for direct coinduction.

We could enlarge the family to include the addition. In a worker that calls the job, we would then have to account for the comparison, both branches of the worker and the code that invokes the callback. A fork would add the entry points of the child threads. Most of these obligations are routine consequences of the specifications we already have. Coinduction up to closure @byco[Thm. 1] lets us derive them as we go.

== Closing entry specifications under proof rules <closure>

A procedure may have several specifications, perhaps because different clients use it with different resources. Let $i$ range over the proposed specifications, including all choices of procedure, argument and logical parameters. Each $i$ determines a precondition $P_i$ and a query $q_i=(msk_i,e_i,Phi_i)$. For a given query, any one of the matching preconditions suffices. Their join is the assertion $B(q)$ in @fig-closure, with $fls$ for a query that has no entry. The reason for taking this particular join is the equivalence
$ B <= X quad <==> quad forall i. med P_i tack.r X(q_i). $
Thus we can reason about all the assumptions at once and still check each procedure separately. This is the existential image of the preconditions along $i mapsto q_i$, as described in @indexed.

#formal(<fig-closure>)[Proof rules for a query $q=(msk,e,Phi)$. The equality in the last rule uses the inclusion of closed proofs in $G$.][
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

For the addition, the rule we need is sequencing. The assertion $bind(X)(q)$ splits the resources between a computation $a$ in the hole of an evaluation context $K$ and a continuation for the rest of $K[a]$. The two parts agree on an intermediate postcondition $Psi$. As in @rules, $K$ must both lift steps out of the hole and reflect steps of the whole expression back into the hole.

Take $K[a]=1+a$ and $Psi(y)=pure(y=n) sep P$. The entry for $job(n)$ justifies the computation in the hole with $H sep P$. The continuation can start with no private cell at all. When it receives $Psi(y)$, it learns that $y=n$ and gets the cell back, so it can justify the arithmetic step and return $n+1$ with $P$. The proof uses the cell twice in sequence and never needs two copies of it.

The operator $G$ in @fig-closure allows four ways to extend a derivation. We may use a closed proof in $nu F$, perform a same-mask update, apply the sequencing rule, or justify one unfolding of $F$. All four rules are monotone in the family $X$ of available judgments. In particular, the antecedent of the wand in the sequencing rule is the chosen postcondition $Psi(v)$. Quantifying over $Psi$ keeps that negative occurrence independent of $X$.

The *proof closure* $C=G^* (B)$ is the least family containing the entries and closed under these rules. We have $B <= C$ and $G(C) <= C$, so the step rule gives $F(C) <= C$. The converse would already say too much. Suppose we enter $tru$ as the precondition of a stuck instruction in the pure machine of @pure-programs. Its entry gives us $tru$ in $C$, whereas the step clause would demand $fls$. To discharge the entries we must check that each of them meets its one-step obligation.

== Coinduction up to proof closure <soundness>

Direct coinduction asks us to find every residual in the proposed family. We would like to look for it anywhere in the proof closure. The two principles have the following forms.
$ B <= F(B) &quad ==> quad B <= nu F, \
  B <= F(G^* (B)) &quad ==> quad G^* (B) <= nu F. $
The second principle requires a condition on the proof rules. Here $B$ specifies what we assume at procedure entries, $G$ tells us how to derive further judgments, and $F$ states the operational obligations of each judgment. A proof rule may use its premises as established judgments and may also need to inspect what they can do next.

To make this precise, take a family $Y$ closed under $G$. The meet $Y and F(Y)$ makes both pieces of information available at each premise. We ask that the rule then justify the next observation of its conclusion, with residuals in $Y$.
$ forall Y. quad G(Y) <= Y quad ==> quad G(Y and F(Y)) <= F(Y) $
At a value, the observation requires the postcondition up to an update. At a non-value, it requires a possible step and an account of every transition. We can check this condition one rule at a time. A family closed under a pointwise join of rules is closed under each rule separately, and the resulting bounds on the conclusions give the desired bound on their join.

#theorem[Coinduction up to proof closure][
  Let $F$ and $G$ be monotone endomaps of a complete lattice. Suppose the pair satisfies the compatibility condition in @fig-closure. For any $B$, put $C=mu X. med B or G(X)$. If $B <= F(C)$, then $C <= nu F$. For the four rules in @fig-closure we have $C=nu F$.
]
#proof To apply coinduction to $C$ we need $C <= F(C)$. Put $D=C and F(C)$. We prove $C <= D$ by induction on the least fixed point defining $C$. It suffices to show
$ B or G(D) <= C and F(C). $
For the first bound, $D <= C$ gives $B or G(D) <= B or G(C) = C$ by monotonicity. For the second, the entries satisfy $B <= F(C)$ by hypothesis. Since $G(C) <= C$, the condition on the rules gives $G(D) <= F(C)$ as well. This completes the induction. We can now project $C <= F(C)$ and conclude $C <= nu F$ by coinduction. In @fig-closure the first disjunct of $G$ gives the reverse inequality $nu F <= C$. #qed

*The closed proof, step and update rules.* To verify the condition for the first rule, observe that closure under this rule gives $nu F <= Y$, whence $nu F=F(nu F) <= F(Y)$. The step rule follows directly from $Y and F(Y) <= Y$ by monotonicity. For the update rule, project $F(Y)$ under the update. At a value we can compose this update with the one that establishes the postcondition. At a non-value we frame the state interpretation into the update and compose it with the opening update in the step clause.

*The sequencing rule.* This is where the two projections of the meet serve different purposes. Assume $bind(Y) <= Y$ and now write $D=Y and F(Y)$. Once we have chosen the witnesses in $bind(D)$, the resources available for $K[a]$ are
$ D(msk,a,Psi) sep L, quad
  L eqdef forall v. med Psi(v) wand D(msk,K[v],Phi). $
We must establish $F(Y)(msk,K[a],Phi)$.

If the hole contains a value $v$, the second projection of $D(msk,v,Psi)$ gives $fupd(msk) Psi(v)$. Framing $L$ into this update lets us apply the continuation at $v$. Its second projection supplies $F(Y)(msk,K[v],Phi)$, into which we can absorb the update. The value in the hole has taken no step. The continuation itself must justify the next observation of the whole expression.

If $a$ is a non-value, so is $K[a]$. This time the step comes from the hole. We use the second projection of $D(msk,a,Psi)$ with the supplied state interpretation and lift a possible step through $K$ to prove reducibility. To cover every transition, consider an arbitrary step of $K[a]$. Reflection gives a step of $a$ to some $a'$ with the same new state and children as the original step. The residual of the whole expression is $K[a']$.

The step clause for $a$ gives us $Y(msk,a',Psi)$. We have carried $L$ through both updates, so by taking the first projection in each of its results we obtain
$ Y(msk,a',Psi) sep (forall v. med Psi(v) wand Y(msk,K[v],Phi)). $
This is an instance of $bind(Y)$ for $K[a']$, hence of $Y$ by closure. The new state interpretation and the children's judgments pass through unchanged. Only the main residual receives the continuation, which is why the continuation may own linear resources. #qed

== Open weakest preconditions <hypotheses>

While verifying a procedure body, we want to use a pending call in much the same way as a call to a verified library. Fix the world and let $hyps$ collect the specifications still to be discharged. The *open weakest precondition* is the assertion
$ wp_msk^hyps e post(Phi) eqdef G^* (hyps)(msk,e,Phi). $
The superscript records the hypotheses of the proof. The machine, the state interpretation and the meaning of the closed judgment $wp$ are all independent of $hyps$.

The first disjunct of $G$ in @fig-closure makes every closed proof available in an open one. When there are no pending hypotheses, the family of entries is $bot$, the constantly false assertion. The premise of the coinduction theorem is then trivial, giving the second law below.
$ wp_msk e post(Phi) &tack.r wp_msk^hyps e post(Phi), \
  wp_msk^bot e post(Phi) &both wp_msk e post(Phi). $
We omit the superscript in the empty case. The implementation uses the closed judgment directly in this case and proves its equivalence to the empty closure.

Return, sequencing and changes of postcondition are available even while hypotheses are pending. For instance, with the identity evaluation context, the sequencing rule and a return in the continuation give
$ wp_msk^hyps e post(Phi) sep (forall v. med Phi(v) wand Psi(v))
    tack.r wp_msk^hyps e post(Psi). $
These rules let us compose calls without inspecting their next steps. The example of the stuck instruction explains why we cannot simply unfold an arbitrary open judgment.

== Passing a recursive callback to a library <traversal>

A closed proof is always available in an open proof. It is tempting to conclude that a theorem about closed programs can also be used unchanged inside a recursive proof. A library that accepts a callback shows where this reasoning breaks down.

Consider a tree copier that delegates the work of copying the children of a node to a separately verified traversal. A tree $t=node(xs)$ contains a finite list of subtrees $xs$. The only step of the copier is
$ (copy(t),sigma) step (mapop(copy,xs),sigma,[]). $
Here $mapop$ calls its first argument on each child and builds a node from the results. The implementer of the traversal can prove a theorem about any callback $f$ that computes a mathematical function $g$ and returns a resource $R$ to its caller.

Suppose the theorem asks for the closed callback specification on the left below. While verifying the copier we have only the open specification on the right, with $f=copy$ and $g$ the identity.
$ &(always forall x. med R wand wp f(x) post(y. med pure(y=g(x)) sep R)) \
  &quad tack.r always forall x. med R wand wp^hyps f(x) post(y. med pure(y=g(x)) sep R). $
Here we have omitted the full mask. Since the callback specification is a premise of the traversal theorem, we would need the entailment in the opposite direction. To supply the closed premise directly we would have to finish verifying the copier before we could use the traversal in its proof.

The library can avoid this circularity by quantifying over $hyps$ in the *whole theorem*. For every $hyps,f,g,R,xs$, it proves
$ &(always forall x. med R wand wp^hyps f(x) post(y. med pure(y=g(x)) sep R)) sep R \
  &quad tack.r wp^hyps mapop(f,xs) post(t. med pure(t=node(upright("map")(g,xs))) sep R). $
Here $mapop$ denotes the program being verified, while $upright("map")$ in the postcondition denotes ordinary list mapping. With an empty list the traversal returns an empty node and the original $R$. On a nonempty list it can reuse the boxed contract for every child, passing the single resource $R$ from one call to the next.

To use the theorem, let $B$ contain the proposed entry for every input tree. The entry rule gives
$ R tack.r wp^B copy(t) post(y. med pure(y=t) sep R). $
After wand introduction and generalization over $t$, the proof has no resource assumptions, so we can introduce the box. This supplies the callback specification for $hyps=B$. We still have $R$ to start the traversal. Mapping the identity over $xs$ gives back $xs$, so the traversal returns the original tree and the resource, just as required by the body of the copier.

Taking $hyps=bot$ gives the usual theorem for closed programs. The author of the traversal library need never know which recursive procedures a client might choose to verify together. In Lean a single implicit parameter determines the hypotheses at both occurrences of $wp$.

== Discharging recursive specifications <groups>

The copier proof meets the premise of the coinduction theorem because a call to $copy$ steps to the very body we have just verified under the proposed contract. The same reasoning works for mutually recursive procedures with different argument types.

Suppose each entry $f_i$ takes a unique step to $b_i$ in every state, leaving the state unchanged and creating no threads. For simplicity, take the same mask $msk$ throughout the group. A convenient proof obligation for each body, quantified over $hyps$ and $i$, is
$ (always forall j. med P_j wand wp_msk^hyps f_j post(Phi_j)) sep P_i
     tack.r wp_msk^hyps b_i post(Phi_i). $
The boxed assumption lets the body call any member of the group whenever it can supply that member's precondition. It may also pass the contract to a library such as the traversal above.

Instantiate $hyps$ with the family $B$ of entries. As in the copier proof, we can derive the boxed assumption from the entry rule alone. The body therefore needs only $P_i$. The call step now yields
$ P_i tack.r F(G^* (B))(q_i). $
Collecting these obligations gives $B <= F(G^* (B))$. By @soundness we can discharge the whole group and obtain $P_i tack.r wp_msk f_i post(Phi_i)$ for every $i$. Logical updates may precede or follow the call step, but an update alone supplies no transition for a non-value.

#theorem[Conservativity][
  For the rules of @fig-closure, $G^* (B)=nu F$ if and only if $B <= nu F$.
]
#proof In one direction, $B <= G^* (B)$. In the other, suppose $B <= nu F$. Unfolding the closed judgment and including closed proofs in the closure gives
$ B <= nu F = F(nu F) <= F(G^* (B)). $
The theorem of @soundness now gives equality. #qed

Thus a collection of already verified procedures contributes no new judgments to the closure. We can verify the strongly connected components of a call graph one at a time, provided the libraries used at each stage accept the callbacks in scope. The resulting closed theorem makes no reference to a table of pending specifications.

The endlessly repeating tail call of @tail passes the entry check too. Extending the conclusion from $nu F$ to $mu F$ would require a separate argument for well-founded descent.

== The rule condition and weak respectfulness <respectfulness>

The condition of @soundness is a form of respectfulness, a notion that arose in work on bisimulation @sang. Ordinary compatibility of $G$ with $F$ requires $G(F(X)) <= F(G(X))$ @up. The program verification theorem of Moore and colleagues @byco[Thm. 1] allows $F(G^* (X))$ on the right. Either hypothesis suffices for our argument. For a $G$-closed family $Y$, we have $Y and F(Y) <= F(Y)$ and $G^* (Y)=Y$.

A more precise comparison is possible with the Paco library. Parameterized coinduction @paco makes hypotheses available to support modular proofs. Its generalization @gpaco incorporates closure under proof rules. In the library, the weak respectfulness condition `wrespectful1` @gpacode for a monotone $G$ has the following form, with inclusion of predicates written as our order.
$ X <= Y, quad X <= F(Y) quad ==> quad G(X) <= F(G^* (Y)) $
Paco's `rclo1` allows a rule to be applied to any subfamily of the closure. For a monotone rule the result is precisely $G^* (Y)=mu Z. med Y or G(Z)$. Weak compatibility in the paper @gpaco[Def. 3.11] is a different condition.

#prop[Two forms of the rule condition][
  For monotone $F$ and $G$, weak respectfulness as displayed above is equivalent to the condition on closed families in @soundness.
]
#proof Given weak respectfulness, let $Y$ be closed and take $X=Y and F(Y)$. Then $G^* (Y)=Y$ gives the required bound. Conversely, put $C=G^* (Y)$. The two premises give $X <= Y <= C$ and $X <= F(Y) <= F(C)$. By monotonicity and the condition at $C$, we obtain $G(X) <= G(C and F(C)) <= F(C)$. #qed

The advantage of the closed-family condition shows up in the sequencing proof. Once we have accounted for the masks, the continuation's resources and all the new threads, $bind(Y) <= Y$ lets us put the residual straight back into its context.
