#import "layout.typ": *
#import "symbols.typ": *

= Recursive specifications <recursion>
#let bind = logic("bind")

== The gap between calls and their residuals <tail>

Consider a tail call $f(x)$ whose only step is to $f(x')$. If a family of entry assertions $B$ covers every such successor, we can try to prove $B <= F(B)$ directly. Coinduction then gives $B <= nu F$. Which family would we choose for the job of @fig-jobs?

Let $P$ be the private cell and $H$ the persistent part of its contract. At an input $n+1$ we wish to prove
$ H sep P tack.r wp job(n+1) post(y. med pure(y=n+1) sep P). $
The first step leaves $1+job(n)$. We have a proposed contract for $job(n)$ returning $n$, but the residual is a different expression and its postcondition demands $n+1$. Adding every residual to the list of entries would expose the context of every call. In the worker, that list would also have to account for the compare-and-swap, the two branches and the library used to invoke the callback. In a concurrent body it might have to specify all the children of a fork.

The difference between a set of entry claims and its closure under proof rules is central to program verification by coinduction @byco[Thm. 1]. We will first describe which judgments may be proved while the entries are pending. We will then prove that a check on just the entries suffices to discharge the whole closure.

== A proof closure <closure>

#formal(<fig-closure>)[Open derivations for $q=(msk,e,Phi)$ and their discharge. The last rule uses the four alternatives in $G$.][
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

Let an entry $i$ have precondition $P_i$ and query $q_i=(msk_i,e_i,Phi_i)$. The index may range over a disjoint union of procedure arguments, including logical parameters. In @fig-closure the existential image of @indexed collects the entries into $B$. A query with no entry contributes $fls$. Different ways of meeting the same query are alternatives. They incur no obligation to supply all the preconditions together.

Let $K$ range over evaluation contexts satisfying the two directions of @rules. The existential in $bind$ chooses a hole together with its intermediate postcondition. As a running example let $K$ add one to its hole and put $Psi(y)=pure(y=n) sep P$. The first factor is obtained from the entry for $job(n)$ with $H sep P$. The second accepts $y=n$ and the returned cell, uses the arithmetic reduction and returns $n+1$ with that cell. No second copy of $P$ is required.

Write $G^* (B)$ for the least family containing $B$ and closed under $G$. The star denotes closure, including the entries themselves. The four disjuncts of $G$ permit a completed proof, a same-mask update, a call with its continuation, or the introduction of one step clause. All are monotone in $X$. In the bind clause the wand has $Psi(v)$ as its input. Choosing $Psi$ by existential quantification keeps this negative occurrence independent of $X$.

Put $C=G^* (B)$. We have $B <= C$ and $G(C) <= C$. These are usable rules for proving $C$, including under logical connectives. They entail $F(C) <= C$. They do not yet give $C <= F(C)$. For example, enter $tru$ for a query whose expression is stuck in the pure model of @pure-programs. The entry is immediately available in $C$ and cannot meet its step clause. Thus an open proof must never be unfolded as though all its hypotheses had been justified.

== Coinduction up to closure <soundness>

Call a family $Y$ closed under $G$ if $G(Y) <= Y$. For a monotone rule operator $G$, use the compatibility test in @fig-closure. The meet $Y and F(Y)$ is pointwise. One may use a premise both as a judgment already available in $Y$ and as a proof that it can answer its next observation with residuals in $Y$. The test asks for one observation of the conclusion. It composes under pointwise disjunction. Indeed, a family closed under the disjunction is closed under each rule, so each test can be applied separately to that same family.

#theorem[Closing the recursive group][
  Let $F$ be monotone, let $G$ satisfy the test, and put $C=mu X. med B or G(X)$. If $B <= F(C)$ then $C <= nu F$. For the four rules of @closure we obtain $C=nu F$.
]
#proof Put $D=C and F(C)$. We show $B or G(D) <= D$. The first projection follows from $D <= C$, monotonicity and $B or G(C) <= C$. For the second, the entry case is exactly $B <= F(C)$. The rule case is $G(D) <= F(C)$ by the test, since $G(C) <= C$. Thus induction on the least fixed point gives $C <= D$. Projecting gives $C <= F(C)$, so coinduction gives $C <= nu F$. The first disjunct of the chosen $G$ contributes $nu F <= C$. #qed

*Checking the four rules.* For the completed judgment, closure means $nu F <= Y$. Hence $nu F = F(nu F) <= F(Y)$. For the step rule use $Y and F(Y) <= Y$ and monotonicity. For the update rule project $F(Y)$ under the update and absorb it. At a value this composes two updates. At a non-value frame the supplied state into the update and compose with the opening of the step clause. None of these cases uses a progress claim about the entries.

The remaining case is bind. Assume $bind(Y) <= Y$ and put $D=Y and F(Y)$. After choosing the witnesses, the hypothesis for the filled expression $K[a]$ supplies
$ D(msk,a,Psi) sep L, quad
  L eqdef forall v. med Psi(v) wand D(msk,K[v],Phi). $
We must produce $F(Y)(msk,K[a],Phi)$.

If $a$ is a value $v$, the second projection of the first factor gives $fupd(msk) Psi(v)$. Frame $L$ into this update. Apply it at $v$, project the step clause of $D(msk,K[v],Phi)$ and absorb the update. A value at the hole has supplied no machine step. It is the continuation that justifies the observation of the whole expression.

If $a$ is a non-value, the filled expression is a non-value. Project the step clause for $a$ and supply the state. Lift a possible step through $K$ to establish progress. Now choose *any* step of $K[a]$. Reflection gives a step of $a$ with residual $a'$, the same new state, the same children and filled residual $K[a']$. Carry $L$ through the two updates and combine it with $Y(msk,a',Psi)$. Project the first conjunct in every result of $L$. This gives an instance of $bind(Y)$ for $K[a']$, hence the required $Y(msk,K[a'],Phi)$. The state and children pass through unchanged. This is why the continuation can contain linear resources. Only the main residual receives it. #qed

*Relation to up-to techniques.* There is a useful way to identify exactly what this proof requires. The notion of respectfulness originates in bisimulation proofs @sang. Ordinary compatibility of an up-to function with $F$ asks for $G(F(X)) <= F(G(X))$ @up. The hypothesis in the program verification theorem of Moore and colleagues @byco[Thm. 1] allows $F(G^* (X))$ on the right, where $G^* (X)$ is the least $G$-closed family containing $X$. Either test suffices here. Apply it to a $G$-closed $Y$ and use $Y and F(Y) <= F(Y)$ and $G^* (Y)=Y$.

There is an even closer match. Generalized parameterized coinduction @gpaco is implemented in Paco. The library's weak respectfulness test, `wrespectful1` @gpacode, reads as follows when inclusion of predicates is interpreted as our order,
$ X <= Y, quad X <= F(Y) quad ==> quad G(X) <= F(G^* (Y)). $
The library's `rclo1` allows a rule to be applied to any subfamily of the closure. For monotone $G$ this gives precisely $G^* (Y)=mu Z. med Y or G(Z)$. This definition in the library is important here. The paper also studies a different condition called weak compatibility @gpaco[Def. 3.11].

#prop[Two forms of the rule test][
  For monotone $F$ and $G$, weak respectfulness as displayed above is equivalent to the test on closed families.
]
#proof For one direction take $X=Y and F(Y)$, with $Y$ closed. For the converse let $C=G^* (Y)$. Then $X <= Y <= C$ and $X <= F(Y) <= F(C)$. By monotonicity and the closed-family test, $G(X) <= G(C and F(C)) <= F(C)$. #qed

The closed-family presentation is particularly useful in the bind case. We could appeal directly to $bind(Y) <= Y$ after reflecting a step. No proof about all possible surrounding rules had to be repeated for this single rule. The application here is to families of resource assertions with a mask protocol, a linear continuation and a variable number of children.

== Open hypotheses and higher-order libraries <hypotheses>

Keep the physical world fixed. Write the pending specifications $hyps$ above $wp$ and the mask below it. The judgment of @traversal is
$ wp_msk^hyps e post(Phi) eqdef G^* (hyps)(msk,e,Phi). $
For an empty group every query has precondition $fls$, giving the bottom family $bot$. The closing premise holds trivially, so
$ wp_msk^bot e post(Phi) both wp_msk e post(Phi). $
We drop the superscript in this case. The implementation computes the closed case directly and proves the equality with the empty closure separately.

An open judgment is an assertion. For any $hyps$, the completed judgment rule in @fig-closure gives
$ wp_msk e post(Phi) tack.r wp_msk^hyps e post(Phi). $
The return, sequencing and postcondition rules still hold. For example, take the identity as the evaluation context. Applying the return rule to the continuation gives
$ wp_msk^hyps e post(Phi) sep (forall v. med Phi(v) wand Psi(v))
    tack.r wp_msk^hyps e post(Psi). $

Why can a library proved for completed programs still be unusable in a recursive proof? Look at the premise of the traversal rule in @traversal. The inclusion above gives
$ &(always forall x. med R wand wp f(x) post(y. med pure(y=g(x)) sep R)) \
  &quad tack.r always forall x. med R wand wp^hyps f(x) post(y. med pure(y=g(x)) sep R). $
The library takes this premise as an *input*. A caller with only the right-hand side would need the reverse entailment to invoke a closed theorem. This negative occurrence blocks a uniform replacement of every judgment in a theorem by a larger one.

Quantify the *whole theorem* over $hyps$. One instantiation then fixes both the callback and the conclusion. For the tree copier, let $B$ contain every entry of the copier. Each entry gives
$ R tack.r wp^B copy(t) post(y. med pure(y=t) sep R). $
Abstract over $t$ and introduce the wand. Since this derivation has no external resource premise, one can box the resulting family when persistence is available. The box supplies the traversal's callback, with the identity as the mathematical function. Supply $R$ separately to traverse the children. This proves the *body* of the copier in the same environment, although the independently developed traversal has never seen $B$.

Parameterized coinduction @paco also makes a set of available hypotheses explicit to support modular proofs. In the present construction the pending entries generate a least closure of proof rules. The greatest fixed point describing execution is fixed before the pending entries are chosen. This order leaves the physical adequacy theorem independent of the syntax of a recursive group.

== Conservativity and linking <groups>

#theorem[Conservativity][
  For the rules of @closure, $G^* (B)=nu F$ if and only if $B <= nu F$.
]
#proof The forward implication uses $B <= G^* (B)$. Conversely, $B <= nu F$ gives $B <= F(nu F) <= F(G^* (B))$ by unfolding and the inclusion of completed proofs. Apply the closing theorem of @soundness. #qed

The check $B <= F(G^* (B))$ is equivalent by adjunction to $P_i tack.r F(G^* (B))(q_i)$ for every entry. In particular, suppose each call $f_i$ makes a pure physical step to body $b_i$. Take all masks to be $msk$ for simplicity. It suffices to check, for every environment $hyps$ and every $i$,
$ (always forall j. med P_j wand wp_msk^hyps f_j post(Phi_j)) sep P_i
     tack.r wp_msk^hyps b_i post(Phi_i). $
Instantiate at $hyps=B$. The entries provide the boxed family exactly as for the copier, so $P_i$ suffices for the body. The pure step turns the body judgment into $F(G^* (B))(q_i)$. Closing the group gives $P_i tack.r wp_msk f_i post(Phi_i)$ for each member. Logical updates can be composed on either side of this proof, but an update alone cannot justify the required observation of a non-value.

For @fig-jobs the index is the disjoint union of job inputs and worker inputs. The two call-entry reductions justify the two checks. A previously proved dependency may be injected by the completed-judgment rule. This allows a program to be verified one strongly connected component at a time, provided higher-order dependencies accept the callbacks in scope. No global table of assumed specifications occurs in the resulting theorem.

The one-step requirement is enough for safety. The loop in @pure-programs satisfies it too. Closing these groups at $mu F$ would therefore be unsound. Recursive total specifications require a separate source of well-founded descent.
