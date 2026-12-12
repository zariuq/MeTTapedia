(* Serialize the ground goal and the clauses of its head's checked HOL definition. *)
fun groundedWith flexible t =
  if numSyntax.is_numeral t then
    let fun peano 0 = "zero" | peano n = "(ap suc " ^ peano (n - 1) ^ ")"
    in peano (Arbnum.toInt (numSyntax.dest_numeral t)) end
  else if is_var t then (if List.exists (fn v => aconv v t) flexible then "$v" else "rigid") ^ String.concat (map (fn c => Int.toString (Char.ord c) ^ "_") (String.explode (#1 (dest_var t))))
  else if is_comb t then let val (f,a) = dest_comb t in "(ap " ^ groundedWith flexible f ^ " " ^ groundedWith flexible a ^ ")" end
  else if aconv t numSyntax.suc_tm then "suc"
  else let val {Thy,Name,...} = dest_thy_const t
       in "k" ^ String.concat (map (fn c => Int.toString (Char.ord c) ^ "_") (String.explode (Thy ^ "." ^ Name))) end;
fun grounded t = groundedWith (free_vars t) t;
fun unary t =
  if numSyntax.is_numeral t then
    if aconv t numSyntax.zero_tm then REFL t
    else let val first = Num_conv.num_CONV t
         in TRANS first (RAND_CONV unary (rhs (concl first))) end
  else if is_comb t then
    let val (a,b) = dest_comb t in MK_COMB (unary a, unary b) end
  else REFL t;
fun clauses theorem =
  let fun separate h = if is_conj (concl h) then separate (CONJUNCT1 h) @ separate (CONJUNCT2 h)
                       else if is_forall (concl h) then separate (SPEC_ALL h) else [h]
  in map (CONV_RULE unary) (separate theorem) end;
val (begin_term, end_term) = dest_eq (concl source_result);
val {Thy=def_thy,Name=def_name,...} = dest_thy_const (#1 (strip_comb begin_term));
val rewrite_library = clauses (DB.fetch def_thy (def_name ^ "_def")) @ clauses arithmeticTheory.ADD;
fun dump_eqs stream =
 let fun emit s = TextIO.output(stream,s ^ "\n")
     fun eq (i,th) = let val (l,r)=dest_eq(concl th)
                       in emit("(clause c" ^ Int.toString i ^ " " ^ grounded l ^ " " ^ grounded r ^ ")") end
 in emit("(goal " ^ grounded begin_term ^ " " ^ grounded end_term ^ ")");
    List.app eq (ListPair.zip(List.tabulate(length rewrite_library, fn i => i),rewrite_library))
 end;
fun perform (directions, i) t =
 let fun at [] = REWR_CONV (List.nth(rewrite_library,i))
       | at (true::ps) = RAND_CONV (at ps)
       | at (false::ps) = RATOR_CONV (at ps)
 in at directions t end;
fun replay_eval instructions =
 let val path = foldl (fn (st,th) => TRANS th (perform st (rhs(concl th)))) (unary begin_term) instructions
     val result=TRANS path (SYM (unary end_term))
 in if aconv (concl result) (concl source_result) andalso null (hyp result) then result
    else raise Fail "evaluation did not yield the source sequent" end;
