fun factsOf h =
 if is_conj(concl h) then factsOf(CONJUNCT1 h) @ factsOf(CONJUNCT2 h)
 else if is_forall(concl h) then factsOf(SPEC_ALL h)
 else [CONV_RULE unary (if is_eq(concl h) then h else EQT_INTRO h)];
val (eval_goals,complete_eval) = eval_tactic ([],concl source_result);
val standard_eqs = List.concat (map factsOf eval_library);
fun sides g = if is_eq g then dest_eq g else (g,T);
fun describe terms =
 let fun emit s = TextIO.output(terms,s ^ "\n")
     fun branch (i,(hs,g)) =
        let val (l,r)=sides g
            val _=emit("(goal b" ^ Int.toString i ^ " " ^ groundedWith [] l ^ " " ^ groundedWith [] r ^ ")")
            fun row (j,h) =
               let val (x,y)=dest_eq(concl h)
                   val rigid=List.concat(map free_vars (hyp h))
                   val flexible=List.filter(fn v => not(List.exists(fn u => aconv u v) rigid)) (free_vars x)
               in emit("(clause b" ^ Int.toString i ^ " c" ^ Int.toString j ^ " " ^ groundedWith flexible x ^ " " ^ groundedWith flexible y ^ ")") end
            val laws = List.concat(map (fn t => factsOf(ASSUME t)) hs) @ standard_eqs
        in List.app row (ListPair.zip(List.tabulate(length laws,fn j=>j),laws)) end
 in List.app branch (ListPair.zip(List.tabulate(length eval_goals,fn j=>j),eval_goals)) end;
fun replay_branches scripts =
 let fun branch ((hs,g),(ls,rs)) =
      let val laws=List.concat(map (fn t => factsOf(ASSUME t)) hs) @ standard_eqs
          fun side stm term =
           let fun step ((path,k),h) =
             let fun conv [] = REWR_CONV (List.nth(laws,k))
                   | conv (true::ps) = RAND_CONV (conv ps)
                   | conv (false::ps) = RATOR_CONV (conv ps)
             in TRANS h (conv path (rhs(concl h))) end
           in foldl step (unary term) stm end
          val (x,y)=sides g
          val proof=TRANS (side ls x) (SYM(side rs y))
      in if is_eq g then proof else EQT_ELIM proof end
     val result=complete_eval (map branch (ListPair.zipEq(eval_goals,scripts)))
 in if aconv(concl result)(concl source_result) andalso null(hyp result) then result
    else raise Fail "branch proof does not close the original sequent" end;
