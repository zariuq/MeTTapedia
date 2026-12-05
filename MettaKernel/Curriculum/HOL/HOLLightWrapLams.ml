(* Run after the byte-checked higher-order x86 development and the structured
   HOL term printers. This producer keeps the machine theorem live. Only the
   lambda-count specialization crosses the wire as a hypothetical HOL proof. *)
let wrap_lams_four_way machine_theorem out_dir =
  let path n = Filename.concat out_dir n in
  let base = SPEC_ALL machine_theorem in
  (* The concrete x86 control interns ^2 at handle 1 in its initial store. *)
  let body = mk_var("body",`:int32`) in
  if not (vfree_in body (concl base)) then failwith "expected the machine body argument";
  let general = INST [`word 1:int32`,body] base in
  let n = mk_var("n",`:int32`) and two = `word 2:int32` in
  if hyp general <> [] || not (vfree_in n (concl general)) then
    failwith "expected the closed x86 contract with a free count";
  let family = ABS n (SYM (EQT_INTRO general)) in
  let result = INST [two,n] general in
  let rows = ref [] and count = ref 0 in
  let push rule args th =
    let id = !count in incr count;
    rows := ("{\"id\":" ^ string_of_int id ^ ",\"rule\":" ^ hol_json_string rule ^
             ",\"arguments\":[" ^ String.concat "," args ^ "],\"theorem\":" ^
             hol_theorem_json th ^ "}") :: !rows;
    (id, th) in
  let cite row = string_of_int (fst row) in
  let assume p = push "ASSUME" [hol_term_json p] (ASSUME p)
  and refl t = push "REFL" [hol_term_json t] (REFL t) in
  let beta t =
    let f,arg = dest_comb t in
    let binder,_ = dest_abs f in
    let trivial = mk_comb(f,binder) in
    let seed = push "BETA" [hol_term_json trivial] (BETA trivial) in
    let entries = "[[" ^ hol_term_json arg ^ "," ^ hol_term_json binder ^ "]]" in
    push "INST" [cite seed;entries] (INST [arg,binder] (snd seed)) in
  let comb a b = push "MK_COMB" [cite a;cite b] (MK_COMB(snd a,snd b))
  and trans a b = push "TRANS" [cite a;cite b] (TRANS (snd a) (snd b))
  and eq_mp a b = push "EQ_MP" [cite a;cite b] (EQ_MP (snd a) (snd b)) in
  let assumed = assume (concl family) in
  let applied = comb assumed (refl two) in
  let left,right = dest_eq(concl(snd applied)) in
  let bl = beta left and br = beta right in
  (* Derive symmetry by primitive congruence so that the same REFL receipt
     occurs twice in the proof graph and is reusable by the frame checker. *)
  let eqop = rator(rator(concl(snd bl))) in
  let refl_left = refl left in
  let reverse = eq_mp (comb (comb (refl eqop) bl) refl_left) refl_left in
  let specialized = trans (trans reverse applied) br in
  let root = eq_mp specialized (assume (concl TRUTH)) in
  let validate th =
    if length(hyp th) <> 2 ||
       not (exists (aconv (concl family)) (hyp th)) ||
       not (exists (aconv (concl TRUTH)) (hyp th)) ||
       not (aconv (concl th) (concl result)) then failwith "wrong specialization";
    let closed = PROVE_HYP TRUTH (PROVE_HYP family th) in
    if hyp closed <> [] || not (aconv (concl closed) (concl result))
    then failwith "machine contract did not discharge the two hypotheses" in
  validate (snd root);
  let write file lines =
    let ch = open_out(path file) in
    Fun.protect ~finally:(fun () -> close_out ch)
      (fun () -> List.iter (fun s -> output_string ch s; output_char ch '\n') lines) in
  write "source-theorem.json" [hol_theorem_json machine_theorem];
  write "nodes.jsonl" (rev !rows);
  write "root.json" ["{\"id\":" ^ cite root ^ ",\"theorem\":" ^ hol_theorem_json(snd root) ^ "}"];
  let consts = Hashtbl.create 80 and ops = Hashtbl.create 32 in
  let rec ty = function
    | Tyvar _ -> ()
    | Tyapp(op,args) -> Hashtbl.replace ops op (length args); List.iter ty args in
  let rec tm = function
    | Var(_,t) -> ty t
    | Const(c,t) -> Hashtbl.replace consts c (); ty t; ty (get_const_type c)
    | Comb(a,b) | Abs(a,b) -> tm a; tm b in
  List.iter tm (concl(snd root)::hyp(snd root)); tm two;
  let sorted h = Hashtbl.fold (fun k _ acc -> k::acc) h [] |> List.sort compare in
  write "signature.json" ["{\"types\":" ^ hol_json_list (fun k ->
    "[" ^ hol_json_string k ^ "," ^ string_of_int(Hashtbl.find ops k) ^ "]") (sorted ops)
    ^ ",\"constants\":" ^ hol_json_list (fun k ->
    "[" ^ hol_json_string k ^ "," ^ hol_type_json(get_const_type k) ^ "]") (sorted consts) ^ "}"];
  Printf.printf "WRAP_LAMS_SOURCE rows=%d types=%d constants=%d retained_preconditions=true\n%!"
    !count (Hashtbl.length ops) (Hashtbl.length consts);
  (* Keep the genuine machine theorem in this process while Tier-0 checks
     and returns its proofs. *)
  let command = ["lake"; "env"; "lean"; "--run"; Sys.getenv "TCALC_WRAP_LEAN"; out_dir] in
  if Sys.command(String.concat " " (map Filename.quote command)) <> 0 then failwith "Tier-0 replay failed";
  let three = INST [`word 3:int32`,n] general in
  if aconv (concl three) (concl result) then failwith "binder count lost in specialization";
  List.iter (fun kind ->
    let th = Tierzero_bridge.replay_holr_file_exn (path (kind ^ ".holr")) in
    validate th;
    Printf.printf "WRAP_LAMS_DISCHARGED %s matches independent INST of byte-checked theorem\n%!" kind)
    ["dag";"flat";"frames";"search"];;

