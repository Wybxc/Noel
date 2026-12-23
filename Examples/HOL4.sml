(* Optional HOL4 probe. EVAL checks closed finite examples in the kernel.
   Run from the project root with hol --noconfig -q Examples/HOL4.sml </dev/null. *)
local
  open HolKernel Parse boolLib bossLib
  fun check label formula =
    let val result = EVAL formula
    in
      if aconv (boolSyntax.rhs (concl result)) boolSyntax.T
      then print ("ok  " ^ label ^ "\n")
      else raise Fail (label ^ "  " ^ thm_to_string result)
    end
in
  (* Replay the representation certificate. The only two premises are the
     interpretation theorem and the client's assertion equality. *)
  val _ =
    let
      val original = ``(denote : 'c -> 'a) c = P``
      val rewrite = ``(P : 'a) = Q``
      val moved = TRANS (ASSUME original) (ASSUME rewrite)
      val rule = DISCH original (DISCH rewrite moved)
    in
      if null (hyp rule) andalso aconv (concl moved) ``(denote : 'c -> 'a) c = Q``
      then print ("ok  " ^ thm_to_string rule ^ "\n")
      else raise Fail "the original code was lost during transport"
    end

  (* No element of the nonempty carrier belongs to the selected domain. *)
  val _ = check "empty domain, vacuous universal and no witness"
    ``let d = (\x:bool. F) in
      EVERY (\x. d x ==> F) [F;T] /\ ~EXISTS d [F;T]``

  (* Functions agree on the input domain {T} and differ at F. *)
  val _ = check "function equality restricted to related inputs"
    ``let rel = (\x y. x = y /\ x) in
      let f = (\x:bool. x) in let g = (\x:bool. T) in
      EVERY (\x. EVERY (\y. rel x y ==> (f x = g y)) [F;T]) [F;T] /\
        (f F <> g F)``

  (* Lists of truth values encode finite conjunctions. Membership in Rep p
     compares the interpretation to p. Agreement also compares the codes. *)
  val _ = check "two codes can denote the same proposition"
    ``let rep = (\p c d. (c = d) /\ (EVERY I c = p)) in
      rep T [T] [T] /\ rep T [T;T] [T;T] /\ ~rep T [T] [T;T]``

  val _ = check "transport an existing witness without selecting a new code"
    ``let c = [T;T] in let rep = (\p d. EVERY I d = p) in
      rep (1n < 2) c /\ rep (2n = 1 + 1) c /\ c <> [T]``

  (* At one invalid resource the only canonical assertion is false. The
     unguarded greatest fixed point of the identity admits true as well. *)
  val _ = check "restrict fixed-point candidates to canonical predicates"
    ``let good = (\p:bool. ~p) in let step = (\p:bool. p) in
      ~EXISTS (\p. good p /\ (p ==> step p) /\ p) [F;T] /\
       EXISTS (\p. (p ==> step p) /\ p) [F;T]``
end;
