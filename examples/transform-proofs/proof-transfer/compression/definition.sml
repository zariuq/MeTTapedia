val structural_rules = CONJUNCTS (concl_source);
fun getCall h = strip_comb(lhs(#2(strip_forall(concl h))));
val (headfun,[exampleArg])=getCall(hd structural_rules);
val domain=type_of exampleArg;
val constructors=TypeBase.constructors_of domain;
fun wordList xs = foldr(fn(x,t)=>"(more "^x^" "^t^")") "end" xs;
fun code v=String.concat(map (fn c=>Int.toString(Char.ord c)^"_") (String.explode v));
fun constantName t=let val {Thy,Name,...}=dest_thy_const t in "k"^code(Thy^"."^Name) end;
val contacts=ref ([]:string list);
fun codeTerm t =
  if is_var t then "(var v" ^ code(#1(dest_var t)) ^ ")"
  else if is_comb t andalso aconv(rator t) headfun andalso is_var(rand t)
       then "(rec v" ^ code(#1(dest_var(rand t))) ^ ")"
  else if is_comb t then "(ap "^codeTerm(rator t)^" "^codeTerm(rand t)^")"
  else let val _=if aconv t headfun then raise Fail "unsaturated recursion" else ()
           val k=constantName t in contacts:=k::(!contacts);"(constant "^k^")" end;
fun argTypes ty=if can dom_rng ty then let val(a,b)=dom_rng ty in a::argTypes b end else [];
fun ctor c="(ctor "^constantName c^" "^wordList(map (fn t=>if t=domain then "recursive" else "data") (argTypes(type_of c)))^")";
fun clause c = let val h=valOf(List.find(fn h=>let val(_,[p])=getCall h in aconv (#1(strip_comb p)) c end)structural_rules)
                   val (_,term)=strip_forall(concl h);val(a,b)=dest_eq term;val(_,args)=strip_comb(rand a)
               in "(clause "^constantName c^" "^wordList(map(fn t=>"v"^code(#1(dest_var t)))args)^" "^codeTerm b^")" end;
fun dumpDeclaration d =
 let val _=if length constructors=length structural_rules then () else raise Fail "repeated or missing constructor"
     val data="(declaration "^wordList(map ctor constructors)^" "^wordList(map clause constructors)^")"
 in List.app(fn k=>TextIO.output(d,"(signature "^k^")\n"))(!contacts); TextIO.output(d,data^"\n") end;
