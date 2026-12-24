#import "layout.typ": *
#import "symbols.typ": *

= Recursion via coinduction up to proof closure <soundness>
#let bind = logic("bind")
#let xs = $arrow(x)$

One step into the traversal may lead to any number of recursive calls to $copy$. To justify the assumption we made about all these calls, we would like to use the coinduction principle for $wp$. We begin with a simpler program for which the principle applies directly.

== Limits of direct coinduction for recursive calls <tail>

Suppose each call $f(x)$ takes a unique step to another call $f(x')$, leaving the state unchanged and spawning no children. Give every call the same precondition and postcondition, and let $B$ be the family consisting of these contracts. The residual expression after each step is another call whose required specification is already present in $B$. Regarding $B$ as a family of preconditions, we can establish the premise of coinduction directly and obtain
$ B <= F(B) quad ==> quad B <= nu F. $
Even an infinite chain of tail calls passes this test. We are proving partial correctness.

One addition changes the argument. Consider a procedure $f$ that takes a step from $f(0)$ to $0$ and from $f(n+1)$ to $1+f(n)$. Let $P$ denote ownership of a private cell that the procedure must preserve. We propose the contracts
$ P tack.r wp f(n) post(y. med pure(y=n) sep P). $
On input $n+1$, the first step leaves the machine executing the expression $1+f(n)$. The contract for $f(n)$ describes the recursive call within this expression, but $B$ contains no specification for the surrounding computation that must return $n+1$. Even the base case leaves us with a value where $B$ mentions only calls.

We could enlarge $B$ to include these intermediate expressions. For $copy$ this would entail describing the intermediate states of a library whose implementation the client never sees. What we already have for the traversal is a *proof* from $B$ (@fig-map). We would like to use that proof in our coinductive argument.

== Proof closure and open judgments <closure>

Let $G$ collect the proof rules available under recursive assumptions. Write $G^* (B)$ for the least family of assertions containing $B$ and closed under these rules. We seek a principle of *coinduction up to proof closure* of the form
$ B <= F(G^* (B)) quad ==> quad G^* (B) <= nu F. $
As with ordinary coinduction, the premise requires every proposed contract to meet the current one-step obligation. The difference is that a residual computation can now be justified by any consequence of the proposed contracts under $G$.

#formal(<fig-closure>)[Proof closure for partial correctness. Each proposed contract gives a precondition $P_i$ at $q_i=(msk_i,e_i,Phi_i)$. We write $q=(msk,e,Phi)$ and let $K$ range over evaluation contexts. The one-step transformer $F$ is defined in @fig-step.][
  *Proposed contracts* $B$ *and sequencing under* $X$
  $ B(q) eqdef ⋁_(q_i=q) P_i quad quad (B <= X quad <==> quad forall i. med P_i tack.r X(q_i)) $
  $ bind(X)(q) eqdef &exists K,a,Psi. med pure(e=K[a]) and (X(msk,a,Psi) sep \
    &quad (forall v. med Psi(v) wand X(msk,K[v],Phi))) $
  *The proof rules* $G$ *and their closure* $G^*$
  $ G(X)(q) &eqdef (nu F)(q) or fupd(msk) X(q) or bind(X)(q) or F(X)(q), \
    G^* (B) &eqdef mu X. med B or G(X) $
  *Open weakest precondition under* $hyps$
  $ wp_msk^hyps e post(Phi) eqdef G^* (hyps)(msk,e,Phi) $
]

Notice what we are inducting on when we use the least fixed point in @fig-closure. For $twp$ it was the remaining computation of a program. For $G^* (B)$ it is the construction of a judgment from hypotheses by proof rules. The least family containing $B$ and closed under these rules may well contain specifications of programs that run forever.

Let $i$ range over all instances of the proposed specifications, including choices of arguments and logical parameters. Each instance requires a resource satisfying $P_i$ to execute $e_i$ at mask $msk_i$ with postcondition $Phi_i$. Write $q_i=(msk_i,e_i,Phi_i)$. Several instances may describe the same expression at the same mask with the same postcondition. Since any one of their preconditions suffices, we take their join at $q_i$. If nothing matches, the precondition is $fls$. The construction is an instance of the existential image along $i mapsto q_i$ from @indexed and allows us to establish $B <= X$ by checking the individual contracts. The hypothesis environment $hyps$ in @hypotheses is an arbitrary family of this type. We use $B$ for the particular group we intend to discharge.

Consider the sequencing rule $bind(X)$. An evaluation context $K$ decomposes the expression into a computation $a$ and the work performed after $a$ returns. As in @rules, the context must lift and reflect steps of its hole while preserving state changes and child threads. The resources are split between a judgment for $a$ with some intermediate postcondition $Psi$ and a continuation that can establish the desired judgment once supplied with $Psi$.

In the addition example, take $K[a]=1+a$ and $Psi(y)=pure(y=n) sep P$. The hypothesis for $f(n)$ justifies the computation in the hole using the entire resource $P$. The continuation initially owns no share of the private cell. When supplied with $Psi(y)$, it learns that $y=n$ and receives the cell back. It can then account for the addition and return $n+1$ together with $P$. The two computations use the same cell in sequence.

The other rules let us use a closed proof, perform a same-mask update, or apply $F$ once. All four rules are monotone in $X$. For sequencing, it is important that the intermediate postcondition $Psi$ is quantified over independently of $X$, so that the antecedent of the continuation wand does not change as $X$ grows. We can therefore define the open weakest precondition introduced in @hypotheses by the least fixed point in @fig-closure. It contains the hypotheses themselves and all the judgments generated from them by the four rules.

These clauses account for @fig-open-rules. The inclusion $B <= G^* (B)$ gives #rule-name[open-assume]. The four disjuncts of $G$ give #rule-name[open-known], #rule-name[open-update], #rule-name[open-cut] and #rule-name[open-step], respectively. At a value, #rule-name[open-step] and same-mask update introduction give #rule-name[open-return]. Taking the identity evaluation context in #rule-name[open-cut] and returning the value in its continuation gives #rule-name[open-wand]. For #rule-name[open-frame], a caller holding $R$ can provide the continuation $forall v. med Phi(v) wand (Phi(v) sep R)$. Equality with the closed judgment in the empty environment will follow from discharge.

The implication in #rule-name[open-step] goes in only one direction. The closure $C=G^* (B)$ satisfies $F(C) <= C$, since application of $F$ is one of its rules. The converse would require every judgment in $C$ to meet the one-step operational condition. Suppose, on the machine of @pure-programs, that $B$ assigns the precondition $tru$ to a stuck instruction. The corresponding open judgment is then $tru$, even though its one-step condition requires $fls$. To justify the proposed contracts, we must establish the missing inclusion $C <= F(C)$.

== A compatibility criterion for proof rules <compatibility>

A client using the traversal theorem of @fig-map should not have to inspect its derivation to establish the one-step obligation of the recursive group. We can do this work once for the proof rules themselves. The property is a form of *weak respectfulness* from the literature on coinduction @sang @gpaco @gpacode. We defer the precise comparison to @respectfulness. The interesting case here is sequencing when the continuation owns resources.

Let $Y$ be any family closed under $G$. At $q=(msk,e,Phi)$, the assertion $Y(q)$ says that the judgment is available for use. The assertion $F(Y)(q)$ says that we can meet the one-step obligation now with residuals in $Y$. For a value, this means establishing the postcondition up to a same-mask update. For a non-value, it means establishing reducibility and accounting for every possible transition. The meet $Y and F(Y)$ requires both properties to hold on the same resource. In particular, it does not require two separate copies of the resources that justify the judgment.

Sequencing shows why both properties are useful. The computation in the hole must satisfy the one-step condition, but the obligation placed on its continuation depends on whether the hole contains a value. If it does, the continuation $K[v]$ must immediately meet the one-step condition of the whole expression. If the hole takes a physical step, the continuation need only remain available as a judgment in $Y$, allowing us to combine it with the residual computation. With the meet, we can choose the appropriate projection once we know which case applies.

The compatibility condition in @fig-discharge requires that applying any proof rule to judgments that meet both requirements again yields a one-step proof.

#formal(<fig-discharge>)[Discharge of cyclic proofs. The first rule applies to monotone $F,G$ satisfying the displayed condition. The second specializes to @fig-closure. All calls $f_i$ are non-values and have exactly the displayed transition in each state.][
  *Compatibility of the proof rules*
  $ forall Y. quad G(Y) <= Y quad ==> quad G(Y and F(Y)) <= F(Y) $
  #named-rules(
    ("rec-discharge", $B <= F(G^* (B))$, $G^* (B) <= nu F$),
    [*Mutually recursive procedures at a common mask* $msk$],
    ("rec-group", $forall i,sigma. med (f_i,sigma) step (b_i,sigma,[]) \
      forall hyps,i. med (forall j. med always (P_j wand wp_msk^hyps f_j post(Phi_j))) sep P_i tack.r wp_msk^hyps b_i post(Phi_i)$,
      $forall i. med P_i tack.r wp_msk f_i post(Phi_i)$),
  )
]

Testing the property on $G$-closed families allows a rule to use the closure when reconstructing a residual judgment. It also lets us check each rule separately. A family closed under their pointwise join is closed under each rule individually, so the conclusions of the separate checks establish the desired bound for their join.

Among the judgments of $C=G^* (B)$, those that already meet the one-step condition form $C and F(C)$. It suffices to show that this smaller family contains $B$ and is closed under $G$.

#theorem[Coinduction up to proof closure][
  Let $F$ and $G$ be monotone endomaps of a complete lattice. Suppose the pair satisfies the compatibility condition in @fig-discharge. For any $B$, put $C=mu X. med B or G(X)$. If $B <= F(C)$, then $C <= nu F$. For the four rules in @fig-closure we have $C=nu F$.
]
#proof
Put $D=C and F(C)$. Since $C$ contains $B$, the premise $B <= F(C)$ gives $B <= D$. By monotonicity, $G(D) <= G(C) <= C$, while compatibility at the closed family $C$ gives $G(D) <= F(C)$. Hence $D$ is closed under $G$.

The minimality of $C$ forces $C <= D$, and consequently $C <= F(C)$. Coinduction gives $C <= nu F$, as asserted by #rule-name[rec-discharge]. In the particular closure of @fig-closure, closed proofs are included by the first disjunct of $G$, so we also have $nu F <= G(C) <= C$ and hence equality.
#qed

*Closed judgments, steps and updates.* For the rule admitting closed proofs, closure of $Y$ gives $nu F <= Y$. It follows from monotonicity of $F$ that $nu F=F(nu F) <= F(Y)$. The step rule similarly follows from $Y and F(Y) <= Y$ and monotonicity of $F$. For the update rule, project the one-step condition $F(Y)$ under the update. At a value, compose this update with the one establishing the postcondition. At a non-value, frame the state interpretation into the update and compose it with the initial update in the step clause. In both cases, the additional same-mask update is absorbed into the one-step condition.

*Sequencing.* Assume $bind(Y) <= Y$ and write $D=Y and F(Y)$. Choosing the witnesses of $bind(D)$ for the expression $K[a]$ gives the separated resources
$ D(msk,a,Psi) sep L, quad
  L eqdef forall v. med Psi(v) wand D(msk,K[v],Phi). $
We must establish $F(Y)(msk,K[a],Phi)$ from these resources.

Suppose first that the hole contains a value $v$. The second projection of $D(msk,v,Psi)$ provides $fupd(msk) Psi(v)$. Frame $L$ through this update and apply the continuation at $v$. From its result, the second projection gives $F(Y)(msk,K[v],Phi)$ under a same-mask update. The preceding argument for updates absorbs $fupd(msk)$ into $F(Y)(msk,K[v],Phi)$. Since the hole contained a value and took no physical step, it is the one-step condition of the continuation that justifies the whole expression.

If $a$ is a non-value, then $K[a]$ is also a non-value, and its next physical step comes from the hole. Supply the state interpretation to the second projection of $D(msk,a,Psi)$ and lift a possible step of $a$ through $K$ to establish reducibility of the whole expression. For any transition of $K[a]$, reflection gives a corresponding transition of $a$ to some $a'$ with the same state change and the same children. The expression left after the step of the whole program is $K[a']$.

After the return update, the obligation for the hole supplies $Y(msk,a',Psi)$. We frame $L$ through both updates and project $Y$ from each result of the continuation, obtaining
$ Y(msk,a',Psi) sep (forall v. med Psi(v) wand Y(msk,K[v],Phi)). $
These resources constitute an instance of $bind(Y)$ for $K[a']$. The closure premise $bind(Y) <= Y$ therefore places the entire residual computation in $Y$, as required by the definition of $F(Y)$. The new state interpretation and the judgments for the children are returned unchanged. Since only the main residual receives the continuation, the argument works even when the continuation holds linear resources.

== Discharge of mutually recursive specifications <groups>

We can now complete the verification of the tree copier from @recursion. Each call to $copy$ takes a unique step into the traversal, leaves the physical state unchanged and spawns no children. The open judgment for the residual program was established in @fig-map. Thus $B <= F(G^* (B))$. Rule #rule-name[rec-discharge] establishes the entire family of contracts in $nu F$. In particular, for every tree $t$, we have
$ R tack.r wp copy(t) post(y. med pure(y=t) sep R). $
The empty family of hypotheses also satisfies the premise of discharge, since it contains no contracts requiring justification. We thus obtain the equality for $hyps=bot$ claimed in @hypotheses, recovering the ordinary closed form of the traversal theorem.

Rule #rule-name[rec-group] in @fig-discharge packages this argument for mutually recursive procedures. Let $i$ range over all call instances of the members of a group, allowing different procedures to have different argument types. The first premise accounts for the transition into each procedure body. The second checks the body with a family of reusable triples, one for every call in the group. Each triple refers to the same environment as the goal. A body may apply the triples directly or pass them to a separately proved library such as the traversal in @traversal.

To justify the group, instantiate the body proofs with $hyps=B$. By the definition of the closure, $B <= G^* (B)$, so each of the proposed specifications holds in the chosen open judgment. For each $j$, wand introduction and boxing at $emp$ yield a reusable triple for $f_j$. Universal introduction then provides the common premise without consuming $P_i$. Applying the body proof and using the assumed call transition from $f_i$ to $b_i$ then gives
$ P_i tack.r F(G^* (B))(q_i). $
Collecting these entailments over all $i$ establishes $B <= F(G^* (B))$ by the equivalence in @closure. The theorem of @compatibility consequently yields the closed specification $P_i tack.r wp_msk f_i post(Phi_i)$ for each call in the group.

Logical updates may occur before and after the call. An update alone cannot establish that a non-value can take a physical step.

#theorem[Conservativity][
  For the rules of @fig-closure, $G^* (B)=nu F$ if and only if $B <= nu F$.
]
#proof
One direction follows from $B <= G^* (B)$. Conversely, suppose $B <= nu F$. Unfolding the closed weakest precondition and using its inclusion in the proof closure gives
$ B <= nu F = F(nu F) <= F(G^* (B)). $
The theorem of @compatibility now gives the required equality.
#qed

Already verified procedures therefore add no new judgments. We can verify successive strongly connected components of a call graph, provided that the higher-order libraries they invoke accept callbacks in the relevant hypothesis environment. As the endlessly repeating tail call from @tail illustrates, discharge establishes partial correctness. A corresponding rule for total correctness would require an additional argument establishing termination.

== Compatibility and weak respectfulness <respectfulness>

The condition used in @compatibility belongs to a family of coinduction principles originating in work on bisimulation @sang. Ordinary compatibility @up and the hypothesis of Moore and colleagues @byco[Thm. 1], translated from powersets into our order, require respectively
$ G(F(X)) <= F(G(X)) quad "and" quad G(F(X)) <= F(G^* (X)). $
Either condition implies ours. For every $G$-closed family $Y$, we have $G(Y) <= Y$ and $G^* (Y)=Y$. Thus either bound yields
$ G(Y and F(Y)) <= G(F(Y)) <= F(Y). $

*Counterexample to ordinary compatibility.* Ordinary compatibility does not hold for the four rules in @fig-closure. Consider a machine with Boolean values, one state interpreted as $emp$, and a single transition $(e,sigma) step (s,sigma,[])$ to a stuck expression $s$. Let $Psi$ accept only true and $Phi$ accept both Boolean values. Define the family $X$ to be $tru$ at every triple $(msk,s,Psi)$ and $fls$ everywhere else. Although $X$ does not itself describe a sound program logic, ordinary compatibility quantifies over all such families.

At the full mask, the transition to $s$ establishes $F(X)(top,e,Psi)$ from $emp$. Every value $v$ also satisfies $F(X)(top,v,Phi)$ from $emp$. Using sequencing with the identity context to weaken the postcondition gives
$ emp tack.r bind(F(X))(top,e,Phi) tack.r G(F(X))(top,e,Phi). $
For the ordinary compatibility bound to hold, we would need to establish $F(G(X))(top,e,Phi)$, whose residual obligation is $G(X)(top,s,Phi)$. The closed judgment $nu F$ and the step rule $F(X)$ cannot establish reducibility of $s$. The same-mask update rule would have to establish $X(top,s,Phi)$, which is false. The sequencing rule also fails. Its hole must use the only judgments available in $X$, namely those for $s$ with postcondition $Psi$. Since $Psi$ accepts true, the continuation for any context $K$ must supply $X(top,K["true"],Phi)$. This assertion is false for *every* $K$ because $Phi != Psi$.

None of the four rules can therefore justify the required residual at $Phi$, and $F(G(X))(top,e,Phi)$ entails $fupd(top) fls$. In the initialized model, adequacy excludes obtaining this update from $emp$, since it would allow us to certify a false postcondition for a returning value.

*Closure bounds and weak respectfulness.* Replacing one application of $G$ on the right-hand side by its entire closure does suffice for the four rules taken together. Put $C=G^* (X)$. Since application of $F$ is one of the rules in $G$,
$ F(X) <= F(C) <= G(C) <= C. $
Consequently, $F(X) <= C and F(C)$, and the condition established in @compatibility yields
$ G(F(X)) <= G(C and F(C)) <= F(C) = F(G^* (X)). $

For sequencing alone, however, the same machine refutes $bind(F(X)) <= F(bind^* (X))$.

Starting from $X$, every judgment obtained by iterating the sequencing rule has postcondition $Psi$. This holds initially by the definition of $X$. In the induction step, the hypothesis implies that the hole computation has postcondition $Psi$. Since $Psi$ holds unconditionally at true, the continuation at true must establish a judgment for the final postcondition. Applying the induction hypothesis to that judgment shows that the final postcondition is again $Psi$. Thus the residual judgment at $Phi$ cannot be obtained through sequencing alone, regardless of how many layers of the rule we apply.

We can therefore use @compatibility to justify sequencing in isolation, without relying on the step rule being present in the same collection. @checking gives the Lean proofs of both separations and of the bound for the combined rules.

The closest existing formulation of our condition is found in the Paco library. Parameterized coinduction @paco supports modular proofs under hypotheses, and its generalization @gpaco incorporates closure under proof rules. For a monotone $G$, the weak respectfulness condition `wrespectful1` @gpacode, with inclusion written as our order, is
$ X <= Y, quad X <= F(Y) quad ==> quad G(X) <= F(G^* (Y)). $
Paco's `rclo1` permits applying a rule to any subfamily of its closure, which for monotone $G$ yields $G^* (Y) = mu Z. med Y or G(Z)$. The term _weak compatibility_ in @gpaco[Def. 3.11] denotes a different condition.

#prop[Two forms of the rule condition][
  For monotone $F$ and $G$, weak respectfulness as displayed above is equivalent to the condition on closed families in @compatibility.
]
#proof
Assume weak respectfulness, let $Y$ be $G$-closed and take $X = Y and F(Y)$. We have $X <= Y$ and $X <= F(Y)$, so weak respectfulness together with $G^* (Y) = Y$ gives the desired bound $G(Y and F(Y)) <= F(Y)$.

Conversely, assume the condition on closed families and put $C = G^* (Y)$. The premises of weak respectfulness give $X <= Y <= C$ and $X <= F(Y) <= F(C)$. Hence $X <= C and F(C)$. By monotonicity of $G$ and the condition applied at the closed family $C$, we obtain $G(X) <= G(C and F(C)) <= F(C)$.
#qed

What matters for Noel is that this existing principle applies to families of assertions. It lets the continuation of an open call own resources, while the library theorem that uses the call remains independent of the recursive group eventually discharged by its client.
