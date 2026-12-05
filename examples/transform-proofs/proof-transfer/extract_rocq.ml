(* Loaded after the original source is checked. Opaque proofs are read from
   Rocq's proof table, with intact de Bruijn indices and case branches. *)
open Names
let getenv = Sys.getenv
let list a = "(" ^ String.concat " " a ^ ")"
let int = string_of_int
let node i = string_of_int i
let keyind (m,i) =
  let p = (Global.lookup_mind m).Declarations.mind_packets.(i) in
  MutInd.to_string m ^ "/" ^ Id.to_string p.Declarations.mind_typename
let keycon ((m,i),j) =
  let p = (Global.lookup_mind m).Declarations.mind_packets.(i) in
  keyind (m,i) ^ "/" ^ Id.to_string p.Declarations.mind_consnames.(j-1)
let level_name u =
 match Univ.Level.var_index u with Some i -> "u"^int i | None ->
   if Univ.Level.is_set u then "Set" else "global"
let universe u = list(List.map(fun (l,k)->list[level_name l;int k])(Univ.Universe.repr u))
let main ~opaque_access =
 let out = open_out (getenv "CURRICULUM_WIRE") in
 let seen = Hashtbl.create 4096 in
 let families = Hashtbl.create 64 in
 let local_constants=Hashtbl.create 32 and roots=Hashtbl.create 64 in
 let generation=ref 0 and base=Global.env() in
 let fresh () = incr generation; !generation in
 let rec visit_at scope env t =
   let key = (if Vars.closed0 t then 0 else scope),t in
   match Hashtbl.find_opt seen key with
   | Some i -> node i
   | None ->
   let visit=visit_at scope env in
   let under env t=visit_at (fresh ()) env t in
   let value = match Constr.kind t with
   | Constr.Rel i -> ["variable";int (i-1)]
   | Constr.Var id -> ["free";Id.to_string id]
   | Constr.Sort (Sorts.Type u) -> ["sort";"Type";universe u]
   | Constr.Sort s -> ["sort";(if Sorts.is_prop s then "Prop" else if Sorts.is_set s then "Set" else if Sorts.is_sprop s then "SProp" else "QSort")]
   | Constr.Prod (n,a,b) -> ["pi";visit a;under (Environ.push_rel (Context.Rel.Declaration.LocalAssum(n,a)) env) b]
   | Constr.Lambda (n,a,b) -> ["lambda";visit a;under (Environ.push_rel (Context.Rel.Declaration.LocalAssum(n,a)) env) b]
   | Constr.LetIn (n,v,a,b) -> ["let";visit a;visit v;under (Environ.push_rel (Context.Rel.Declaration.LocalDef(n,v,a)) env) b]
   | Constr.Cast (v,_,a) -> ["cast";visit a;visit v]
   | Constr.App (f,xs) -> "apply"::visit f::Array.to_list (Array.map visit xs)
   | Constr.Const (c,u) ->
       let n=Constant.to_string c in
       if String.starts_with ~prefix:"CourseOriginal." n then Hashtbl.replace local_constants n c;
       ["constant";n;list(Array.to_list(Array.map level_name (snd(UVars.Instance.to_array u))))]
   | Constr.Ind (i,u) -> Hashtbl.replace families i u; ["inductive";keyind i]
   | Constr.Construct ((i,_) as c,u) -> Hashtbl.replace families i u; ["constructor";keycon c]
   | Constr.Proj (p,_,v) -> ["projection";Constant.to_string (Projection.constant p);visit v]
   | Constr.Case (ci,u,params,((ctx,ret),rel),inv,v,bs) ->
      Hashtbl.replace families ci.ci_ind u;
      let _,(predicate,_),_,_,branches=Inductive.expand_case env (ci,u,params,((ctx,ret),rel),inv,v,bs) in
      let close nas expanded body =
        let decls,_=Term.decompose_lambda_n_decls (Array.length nas) expanded in
        let env'=Environ.push_rel_context decls env in
        list [int(Array.length nas);under env' body],env' in
      let pred,inner=close ctx predicate ret in
      let sort=Retyping.get_sort_of inner (Evd.from_env inner) (EConstr.of_constr ret) in
      let elim=if Sorts.is_prop (EConstr.ESorts.kind (Evd.from_env inner) sort) then "Prop" else "Type" in
      let sg=Evd.from_env env in
      let vi=Retyping.get_type_of_constr env v in
      let (_,args)=Inductiveops.find_mrectype_vect env sg (EConstr.of_constr vi) in
      let inds=Array.sub args ci.ci_npar (Array.length args-ci.ci_npar) in
      let iv = match inv with Constr.NoInvert -> [] | Constr.CaseInvert a -> Array.to_list (Array.map visit a.indices) in
      ["case";keyind ci.ci_ind;list(Array.to_list(Array.map visit params));pred;list iv;visit v;
       list(Array.to_list(Array.mapi(fun i (ns,b)->fst(close ns branches.(i) b)) bs));
       elim;list(Array.to_list(Array.map(fun x->visit(EConstr.Unsafe.to_constr x))inds))]
   | Constr.Fix ((decr,i),(ns,ts,bs)) -> let recenv=Environ.push_rec_types (ns,ts,bs) env in
       ["fix";int i;list(Array.to_list(Array.map int decr));list(Array.to_list(Array.map visit ts)); list(Array.to_list(Array.map (under recenv) bs))]
   | Constr.CoFix (i,(ns,ts,bs)) -> let recenv=Environ.push_rec_types (ns,ts,bs) env in
       ["cofix";int i;list(Array.to_list(Array.map visit ts));list(Array.to_list(Array.map (under recenv) bs))]
   | _ -> ["unsupported";"rocq-primitive"]
   in let i=Hashtbl.length seen in Hashtbl.add seen key i;
   Printf.fprintf out "%s\n" (list ["node";int i;list value]);node i
 in
 let visit=visit_at 0 base in
 String.split_on_char ',' (getenv "CURRICULUM_DECLS")
 |> List.iter(fun short->
    let q=Nametab.locate (Libnames.qualid_of_string short) in
    match q with
    | GlobRef.ConstRef c ->
      Hashtbl.replace roots (Constant.to_string c) ();
      let info=Global.lookup_constant c in
      (match Global.body_of_constant opaque_access c with
       | Some(body,_,_) -> let ty=visit info.const_type in let b=visit body in let q,u = match info.const_universes with
         | Declarations.Monomorphic -> 0,0
         | Declarations.Polymorphic ctx -> UVars.AbstractContext.size ctx in
         (match info.const_universes with
         | Declarations.Polymorphic ctx ->
           let cs=UVars.UContext.constraints (UVars.AbstractContext.repr ctx) in
           let rel = function Univ.Lt -> "lt" | Univ.Le -> "le" | Univ.Eq -> "eq" in
           let xs=List.map (fun (a,r,b)->list[level_name a;rel r;level_name b]) (Univ.Constraints.elements cs) in
           Printf.fprintf out "%s\n" (list["level-context";short;int q;int u;list xs])
         | _ -> ());
         Printf.fprintf out "%s\n"(list ["entry";short;Constant.to_string c;ty;b;int(q+u)])
       | None -> failwith ("no proof body for "^short))
    | _ -> failwith ("not a constant: "^short));
 let emitted=Hashtbl.create 64 in
 let rec emit_families () =
   let pending=Hashtbl.fold(fun i u acc -> if Hashtbl.mem emitted i then acc else (i,u)::acc) families [] in
   List.iter(fun (((m,idx) as i),u)->
     Hashtbl.add emitted i ();
     let block=Global.lookup_mind m in
     let packet=block.Declarations.mind_packets.(idx) in
     let tag=keyind i in
     if String.starts_with ~prefix:"CourseOriginal." tag ||
        List.mem (Id.to_string packet.mind_typename) ["eq";"NoDup";"nat";"list";"bool";"option";"prod";"and";"or";"False";"ex";"sig";"sigT";"sumbool"] then (
       let a=visit (EConstr.Unsafe.to_constr (Inductiveops.type_of_inductive (Global.env()) (i,EConstr.EInstance.make u))) in
       let cs=Array.to_list(Array.mapi (fun n _ ->
         let c=(i,n+1) in list [keycon c;visit(EConstr.Unsafe.to_constr (Inductiveops.type_of_constructor (Global.env()) (c,EConstr.EInstance.make u)))]) packet.mind_consnames) in
       Printf.fprintf out "%s\n" (list ["family";tag;int block.mind_nparams;a;list cs]))
   ) pending;
   if pending<>[] then emit_families ()
 in
 let rec extras () =
   emit_families ();
   let pending=Hashtbl.fold(fun n c acc->if Hashtbl.mem roots n then acc else (n,c)::acc) local_constants [] in
   List.iter(fun (n,c)->
      Hashtbl.add roots n ();
      if not(List.exists(fun suffix->String.ends_with ~suffix n) ["_ind";"_rec";"_rect";"_sind"]) then
       let ty=visit (Global.lookup_constant c).const_type in
       match Global.body_of_constant opaque_access c with
       | Some(b,_,_)->let b=visit b in Printf.fprintf out "%s\n"(list ["helper";n;ty;b])
       | None->Printf.fprintf out "%s\n"(list ["assumption";n;ty])
   ) pending;
   if pending<>[] then extras ()
 in extras ();close_out out

