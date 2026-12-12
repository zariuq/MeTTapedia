val (branches, close_result) =
 (REPEAT (GEN_TAC ORELSE DISCH_TAC) THEN CONV_TAC (DEPTH_CONV ETA_CONV)) ([],concl source_result);
val (assumptions,final_goal) = case branches of [g] => g | _ => raise Fail "Horn goals";
fun hornForms th =
 if is_forall(concl th) then hornForms (SPEC_ALL th)
 else if is_conj(concl th) then hornForms(CONJUNCT1 th) @ hornForms(CONJUNCT2 th)
 else [CONV_RULE (DEPTH_CONV ETA_CONV) th];
val horn_facts=List.concat(map hornForms ((map ASSUME assumptions) @ horn_library));
fun hornDump stream =
 let fun emit s = TextIO.output(stream,s^"\n")
     fun decl (j,h) =
     let val (pre,post)=strip_imp(concl h)
         val rigid=List.concat(map free_vars (hyp h))
         val vars=List.filter(fn v=>not(List.exists(fn x=>aconv x v) rigid))(free_vars(concl h))
     in emit ("(rule-data c" ^ Int.toString j ^ " (" ^ String.concatWith " " (map (groundedWith vars) pre)
              ^ ") " ^ groundedWith vars post ^ ")") end
 in emit("(target "^groundedWith [] final_goal^")"); List.app decl (ListPair.zip(List.tabulate(length horn_facts,fn j=>j),horn_facts)) end;
datatype recipe = Cite of int * recipe list;
fun buildHorn (Cite(i,kids)) =
 let val rule=List.nth(horn_facts,i)
 in foldl(fn(child,th)=>MATCH_MP th (buildHorn child)) rule kids end;
fun finishHorn proof =
 let val out=close_result [PART_MATCH I (buildHorn proof) final_goal]
 in if null(hyp out) andalso aconv(concl out)(concl source_result) then out else raise Fail "invalid Horn proof" end;
