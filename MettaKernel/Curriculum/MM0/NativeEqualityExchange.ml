(* A live fusion.ml theorem from each equality export, compared with a direct
   HOL Light proof. DISCH_ALL continues from the returned theorem in process. *)
let () =
  let p = mk_var("mm0_point",bool_ty)
  and x = mk_var("mm0_x",bool_ty)
  and y = mk_var("mm0_y",bool_ty)
  and z = mk_var("mm0_z",bool_ty) in
  let direct1 = TRANS (REFL p) (REFL p) in
  let direct2 = TRANS (ASSUME(mk_eq(x,y))) (ASSUME(mk_eq(y,z))) in
  let agreed a b = aconv (concl a) (concl b) && length(hyp a) = length(hyp b) &&
    forall (fun h -> exists (aconv h) (hyp b)) (hyp a) in
  List.iter (fun (i,expected) ->
    List.iter (fun kind ->
      let file = Filename.concat Sys.argv.(1) (string_of_int i ^ "." ^ kind ^ ".holr") in
      let th = Tierzero_bridge.replay_holr_file_exn file in
      if not(agreed th expected) || hyp(DISCH_ALL th) <> [] then
        failwith "HOL Light source proof differs from MMB crossing")
      ["dag";"flat";"frames"]) [2,direct1;3,direct2];
  print_endline "MM0_EQUALITY_NATIVE_OK (six live HOL Light roots, all hypotheses checked)";;
