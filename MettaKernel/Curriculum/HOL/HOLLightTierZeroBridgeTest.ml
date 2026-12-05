(* ========================================================================= *)
(* HOLLightTierZeroBridgeTest.ml                                             *)
(*                                                                           *)
(* Classification: calibration fixture / reusable live HOL Light test.       *)
(*                                                                           *)
(* Compiled against Hol_lib (`hol_lib.cmxa`) and `HOLLightTierZeroBridge`    *)
(* to verify:                                                                *)
(*   1. Genuine `thm` import from shared HOLR v1 streams AND typed           *)
(*      chronological primitive-request DAGs (all ten fusion.ml rules).      *)
(*   2. Actual in-process HOL Light LCF continuation on imported theorems    *)
(*      using derived rules (`DISCH`, `CONJ`, `GEN`, `SPEC`, `MP`) and live  *)
(*      tactics (`prove`, `DISCH_TAC`, `ACCEPT_TAC`).                        *)
(*   3. Exhaustive negative controls (mismatched EQ_MP, swapped parents,     *)
(*      forged claims, bad chronology, forbidden axiom/declaration opcodes,  *)
(*      probe mode, corrupted checksum/digest) with zero theory mutation.    *)
(* ========================================================================= *)

open Tierzero_bridge;;

let test_count = ref 0;;

let assert_true label cond =
  incr test_count;
  if not cond then failwith ("HOLLightTierZeroBridgeTest FAIL: " ^ label);;

let assert_ok label = function
    Ok x -> incr test_count; x
  | Error e ->
      failwith ("HOLLightTierZeroBridgeTest FAIL (" ^ label ^ "): unexpected error: "
                ^ string_of_error e);;

let assert_err label pred = function
    Ok _ ->
      failwith ("HOLLightTierZeroBridgeTest FAIL (" ^ label ^ "): unexpectedly accepted")
  | Error e ->
      incr test_count;
      if not (pred e) then
        failwith ("HOLLightTierZeroBridgeTest FAIL (" ^ label ^ "): wrong error: "
                  ^ string_of_error e);;

let run_suite fixture_dir =
  (* Snapshot live HOL Light theory state before any tests run. *)
  let types_before = types () in
  let consts_before = constants () in
  let axioms_before = axioms () in

  let fx name = Filename.concat fixture_dir name in

  (* Common HOL types and terms built via fusion.ml constructors. *)
  let ty_a = mk_vartype "A" in
  let ty_b = bool_ty in
  let ty_aa = mk_type ("fun", [ty_a; ty_a]) in
  let ty_ab = mk_type ("fun", [ty_a; ty_b]) in
  let ty_eq ty = mk_type ("fun", [ty; mk_type ("fun", [ty; ty_b])]) in
  let mk_eq_raw ty l r =
    let eq_c = mk_const ("=", [(ty, ty_a)]) in
    ignore (ty_eq ty);
    mk_comb (mk_comb (eq_c, l), r) in

  let p = mk_var ("p", ty_b) in
  let q = mk_var ("q", ty_b) in
  let x = mk_var ("x", ty_a) in
  let y = mk_var ("y", ty_a) in
  let a = mk_var ("a", ty_a) in
  let b = mk_var ("b", ty_a) in
  let c = mk_var ("c", ty_a) in
  let f = mk_var ("f", ty_aa) in
  let pred_p = mk_var ("P", ty_ab) in

  (* --------------------------------------------------------------------- *)
  (* 1. Shared HOLR v1 import -> live HOL Light LCF continuation           *)
  (* --------------------------------------------------------------------- *)
  let th_pos = assert_ok "holr pos_assume_refl_eqmp"
    (replay_holr_file_thm (fx "pos_assume_refl_eqmp.holr")) in
  assert_true "pos sequent canonical"
    (canonical_sequent th_pos = "(thm ((v \"p\" (T \"bool\"))) (v \"p\" (T \"bool\")))");
  assert_true "pos hyps = [p]" (hyp th_pos = [p]);
  assert_true "pos concl = p" (aconv (concl th_pos) p);

  (* Continue with full HOL Light derived rules in the SAME live process! *)
  let th_imp = DISCH p th_pos in
  assert_true "live DISCH closed" (hyp th_imp = []);
  assert_true "live DISCH conclusion p ==> p" (aconv (concl th_imp) (mk_imp (p, p)));

  let th_conj = CONJ th_pos th_pos in
  let th_imp_conj = DISCH p th_conj in
  let th_forall = GEN p th_imp_conj in
  assert_true "live CONJ+DISCH+GEN closed" (hyp th_forall = []);
  assert_true "live CONJ+DISCH+GEN conclusion"
    (aconv (concl th_forall) (mk_forall (p, mk_imp (p, mk_conj (p, p)))));

  let th_spec_t = SPEC (mk_const ("T", [])) th_forall in
  let th_t_and_t = MP th_spec_t TRUTH in
  assert_true "live SPEC+MP TRUTH closed" (hyp th_t_and_t = []);
  assert_true "live SPEC+MP TRUTH concl"
    (aconv (concl th_t_and_t) (mk_conj (mk_const ("T", []), mk_const ("T", []))));

  (* Continue with live HOL Light tactic engine (`prove`) consuming `th_pos`! *)
  let th_tactic = prove (mk_imp (p, p), DISCH_TAC THEN ACCEPT_TAC th_pos) in
  assert_true "live tactic prove closed" (hyp th_tactic = []);
  assert_true "live tactic prove concl" (aconv (concl th_tactic) (mk_imp (p, p)));

  (* Check diamond-shared HOLR stream & sealed policy=2 HOLR stream & label lookup *)
  let th_diamond = assert_ok "holr pos_shared_diamond_eqmp"
    (replay_holr_file_thm (fx "pos_shared_diamond_eqmp.holr")) in
  assert_true "diamond DISCH matches"
    (aconv (concl (DISCH p th_diamond)) (mk_imp (p, p)));

  let r_sealed = assert_ok "holr pos_policy2_sealed"
    (replay_holr_file (fx "pos_policy2_sealed.holr")) in
  assert_true "sealed 1 emission" (List.length r_sealed.emitted = 1);
  assert_true "sealed label match"
    (match List.assoc_opt "sealed_assume_refl_eqmp" r_sealed.labeled with
       Some th -> hyp th = [p] && aconv (concl th) p
     | None -> false);

  (* All ten primitive rules via shared HOLR v1 file + live continuation *)
  let r_ten = assert_ok "holr pos_all_ten_primitives"
    (replay_holr_file (fx "pos_all_ten_primitives.holr")) in
  assert_true "all_ten emitted 3 roots" (List.length r_ten.emitted = 3);
  (match r_ten.emitted with
     [th_eqmp; th_inst; th_inst_ty] ->
       assert_true "all_ten root0 [p] |- p" (hyp th_eqmp = [p] && aconv (concl th_eqmp) p);
       assert_true "all_ten root0 live DISCH" (hyp (DISCH p th_eqmp) = []);
       assert_true "all_ten root1 |- y = y"
         (hyp th_inst = [] && aconv (concl th_inst) (mk_eq_raw ty_a y y));
       let xb = mk_var ("x", ty_b) in
       assert_true "all_ten root2 |- (x:bool) = (x:bool)"
         (hyp th_inst_ty = [] && aconv (concl th_inst_ty) (mk_eq_raw ty_b xb xb));
       let th_inst_cont = TRANS th_inst_ty (REFL xb) in
       assert_true "all_ten live TRANS continuation"
         (hyp th_inst_cont = [] && aconv (concl th_inst_cont) (mk_eq_raw ty_b xb xb))
   | _ -> assert_true "all_ten expected 3 theorems" false);

  (* --------------------------------------------------------------------- *)
  (* 2. Typed chronological primitive-request DAG (all ten rules)          *)
  (* --------------------------------------------------------------------- *)
  let fx_tm = mk_comb (f, x) in
  let lam_y_fx = mk_abs (y, fx_tm) in
  let id_x = mk_comb (mk_abs (x, x), x) in
  let xb = mk_var ("x", ty_b) in
  let dag_all_ten = [
    { id = 7; request = Req_refl x; parents = [];
      claim = Some ([], mk_eq_raw ty_a x x) };
    { id = 1009; request = Req_trans; parents = [7; 7]; (* repeated parent edge! *)
      claim = Some ([], mk_eq_raw ty_a x x) };
    { id = 0; request = Req_refl f; parents = [];
      claim = Some ([], mk_eq_raw ty_aa f f) };
    { id = 3; request = Req_mk_comb; parents = [0; 1009];
      claim = Some ([], mk_eq_raw ty_a fx_tm fx_tm) };
    { id = 8; request = Req_abs y; parents = [3];
      claim = Some ([], mk_eq_raw ty_aa lam_y_fx lam_y_fx) };
    { id = 9; request = Req_beta id_x; parents = [];
      claim = Some ([], mk_eq_raw ty_a id_x x) };
    { id = 12; request = Req_assume p; parents = [];
      claim = Some ([p], p) };
    { id = 13; request = Req_deduct_antisym; parents = [12; 12];
      claim = Some ([], mk_eq_raw ty_b p p) };
    { id = 14; request = Req_eq_mp; parents = [13; 12];
      claim = Some ([p], p) };
    { id = 15; request = Req_inst [(y, x)]; parents = [1009];
      claim = Some ([], mk_eq_raw ty_a y y) };
    { id = 99999; request = Req_inst_type [(ty_b, ty_a)]; parents = [7];
      claim = Some ([], mk_eq_raw ty_b xb xb) };
  ] in
  let th_dag14 = assert_ok "dag all_ten root 14" (check_dag dag_all_ten 14) in
  assert_true "dag root 14 live DISCH"
    (hyp (DISCH p th_dag14) = [] && aconv (concl (DISCH p th_dag14)) (mk_imp (p, p)));
  let th_dag_inst_ty = assert_ok "dag all_ten root 99999" (check_dag dag_all_ten 99999) in
  assert_true "dag root 99999 concl"
    (hyp th_dag_inst_ty = [] && aconv (concl th_dag_inst_ty) (mk_eq_raw ty_b xb xb));

  (* Congruence rewriting DAG: a = b, P a |- P b -> live DISCH twice! *)
  let eq_ab = mk_eq_raw ty_a a b in
  let pa = mk_comb (pred_p, a) in
  let pb = mk_comb (pred_p, b) in
  let dag_cong = [
    { id = 1; request = Req_assume eq_ab; parents = []; claim = None };
    { id = 2; request = Req_refl pred_p; parents = []; claim = None };
    { id = 3; request = Req_mk_comb; parents = [2; 1];
      claim = Some ([eq_ab], mk_eq_raw ty_b pa pb) };
    { id = 4; request = Req_assume pa; parents = []; claim = None };
    (* Reordered and duplicated hypotheses in claim must be accepted up to set aconv *)
    { id = 5; request = Req_eq_mp; parents = [3; 4];
      claim = Some ([eq_ab; pa; eq_ab], pb) };
  ] in
  let th_cong = assert_ok "dag congruence a=b, P a |- P b" (check_dag dag_cong 5) in
  let th_cong_closed = DISCH eq_ab (DISCH pa th_cong) in
  assert_true "live congruence DISCH closed" (hyp th_cong_closed = []);
  assert_true "live congruence DISCH concl"
    (aconv (concl th_cong_closed) (mk_imp (eq_ab, mk_imp (pa, pb))));

  (* Alpha-equivalent hypothesis claim acceptance *)
  let ax = mk_comb (mk_abs (x, p), x) in
  let ay = mk_comb (mk_abs (y, p), x) in
  let th_alpha = assert_ok "dag alpha claim"
    (check_dag [{ id = 1; request = Req_assume ax; parents = []; claim = Some ([ay; ax], ay) }] 1) in
  assert_true "dag alpha hyp" (List.length (hyp th_alpha) = 1 && aconv (concl th_alpha) ax);

  (* --------------------------------------------------------------------- *)
  (* 3. Negative controls: typed DAG                                       *)
  (* --------------------------------------------------------------------- *)
  (* 3a. Mismatched EQ_MP LHS (REFL q vs ASSUME p) *)
  assert_err "dag neg eqmp mismatch lhs"
    (function Kernel_refused ("EQ_MP", "EQ_MP") -> true | _ -> false)
    (check_dag [
      { id = 0; request = Req_assume p; parents = []; claim = None };
      { id = 1; request = Req_refl q; parents = []; claim = None };
      { id = 2; request = Req_eq_mp; parents = [1; 0]; claim = None };
    ] 2);

  (* 3b. Non-equality first premise to EQ_MP *)
  assert_err "dag neg eqmp non-eq"
    (function Kernel_refused ("EQ_MP", "EQ_MP") -> true | _ -> false)
    (check_dag [
      { id = 0; request = Req_assume p; parents = []; claim = None };
      { id = 1; request = Req_eq_mp; parents = [0; 0]; claim = None };
    ] 1);

  (* 3c. Swapped ordered parents on EQ_MP ([0; 1] instead of [1; 0]) *)
  assert_err "dag neg eqmp swapped parents"
    (function Kernel_refused ("EQ_MP", "EQ_MP") -> true | _ -> false)
    (check_dag [
      { id = 0; request = Req_assume p; parents = []; claim = None };
      { id = 1; request = Req_refl p; parents = []; claim = None };
      { id = 2; request = Req_eq_mp; parents = [0; 1]; claim = None };
    ] 2);

  (* 3d. Swapped ordered parents on TRANS (a=b, b=c passed as [bc; ab]) *)
  let eq_bc = mk_eq_raw ty_a b c in
  assert_err "dag neg trans swapped parents"
    (function Kernel_refused ("TRANS", "TRANS") -> true | _ -> false)
    (check_dag [
      { id = 0; request = Req_assume eq_ab; parents = []; claim = None };
      { id = 1; request = Req_assume eq_bc; parents = []; claim = None };
      { id = 2; request = Req_trans; parents = [1; 0]; claim = None };
    ] 2);

  (* 3e. Non-bool ASSUME *)
  assert_err "dag neg assume non-bool"
    (function Kernel_refused ("ASSUME", _) -> true | _ -> false)
    (check_dag [{ id = 0; request = Req_assume x; parents = []; claim = None }] 0);

  (* 3f. ABS on variable free in hypothesis *)
  let eq_xx = mk_eq_raw ty_a x x in
  assert_err "dag neg abs var free in hyp"
    (function Kernel_refused ("ABS", "ABS") -> true | _ -> false)
    (check_dag [
      { id = 0; request = Req_assume eq_xx; parents = []; claim = None };
      { id = 1; request = Req_abs x; parents = [0]; claim = None };
    ] 1);

  (* 3g. Forged claim dropping hypothesis *)
  assert_err "dag neg forged hyp drop"
    (function Claim_mismatch _ -> true | _ -> false)
    (check_dag [
      { id = 0; request = Req_assume p; parents = []; claim = Some ([], p) };
    ] 0);

  (* 3h. Forged claim with extra hypothesis *)
  assert_err "dag neg forged extra hyp"
    (function Claim_mismatch _ -> true | _ -> false)
    (check_dag [
      { id = 0; request = Req_assume p; parents = []; claim = Some ([p; q], p) };
    ] 0);

  (* 3i. Forged wrong conclusion *)
  assert_err "dag neg forged wrong concl"
    (function Claim_mismatch _ -> true | _ -> false)
    (check_dag [
      { id = 0; request = Req_refl x; parents = []; claim = Some ([], mk_eq_raw ty_a y y) };
    ] 0);

  (* 3j. Chronology, arity, ID, and root controls *)
  assert_err "dag neg forward ref"
    (function Missing_parent (1, 0) -> true | _ -> false)
    (check_dag [
      { id = 1; request = Req_trans; parents = [0; 0]; claim = None };
      { id = 0; request = Req_refl x; parents = []; claim = None };
    ] 1);

  assert_err "dag neg self ref"
    (function Missing_parent (0, 0) -> true | _ -> false)
    (check_dag [
      { id = 0; request = Req_trans; parents = [0; 0]; claim = None };
    ] 0);

  assert_err "dag neg duplicate id"
    (function Duplicate_node 7 -> true | _ -> false)
    (check_dag [
      { id = 7; request = Req_refl x; parents = []; claim = None };
      { id = 7; request = Req_refl x; parents = []; claim = None };
    ] 7);

  assert_err "dag neg negative id"
    (function Malformed _ -> true | _ -> false)
    (check_dag [
      { id = -1; request = Req_refl x; parents = []; claim = None };
    ] (-1));

  assert_err "dag neg wrong arity"
    (function Wrong_arity (1, "TRANS", 2, 1) -> true | _ -> false)
    (check_dag [
      { id = 0; request = Req_refl x; parents = []; claim = None };
      { id = 1; request = Req_trans; parents = [0]; claim = None };
    ] 1);

  assert_err "dag neg missing root"
    (function Missing_root 99 -> true | _ -> false)
    (check_dag [{ id = 0; request = Req_refl x; parents = []; claim = None }] 99);

  (* Row AFTER root_id must still be checked! *)
  assert_err "dag neg invalid row after root"
    (function Kernel_refused ("ASSUME", _) -> true | _ -> false)
    (check_dag [
      { id = 0; request = Req_refl x; parents = []; claim = None };
      { id = 1; request = Req_assume x; parents = []; claim = None };
    ] 0);

  (* --------------------------------------------------------------------- *)
  (* 4. Negative controls: shared HOLR v1 files                            *)
  (* --------------------------------------------------------------------- *)
  assert_err "holr neg eqmp mismatch lhs"
    (function Kernel_refused ("EQ_MP", "EQ_MP") -> true | _ -> false)
    (replay_holr_file (fx "neg_eqmp_mismatch_lhs.holr"));

  assert_err "holr neg eqmp non-eq"
    (function Kernel_refused ("EQ_MP", "EQ_MP") -> true | _ -> false)
    (replay_holr_file (fx "neg_eqmp_non_eq.holr"));

  assert_err "holr neg forged hyp drop"
    (function Claim_mismatch _ -> true | _ -> false)
    (replay_holr_file (fx "neg_forged_hyp_drop.holr"));

  assert_err "holr neg disallowed NEW_AXIOM"
    (function Disallowed_opcode (0x22, "NEW_AXIOM") -> true | _ -> false)
    (replay_holr_file (fx "neg_new_axiom.holr"));

  assert_err "holr neg disallowed NEW_CONSTANT"
    (function Disallowed_opcode (0x21, "NEW_CONSTANT") -> true | _ -> false)
    (replay_holr_file (fx "neg_new_constant.holr"));

  assert_err "holr neg disallowed NEW_TYPE"
    (function Disallowed_opcode (0x20, "NEW_TYPE") -> true | _ -> false)
    (replay_holr_file (fx "neg_new_type.holr"));

  assert_err "holr neg disallowed NEW_DEFINITION"
    (function Disallowed_opcode (0x23, "NEW_DEFINITION") -> true | _ -> false)
    (replay_holr_file (fx "neg_new_definition.holr"));

  assert_err "holr neg probe flags rejected"
    (function Malformed _ -> true | _ -> false)
    (replay_holr_file (fx "neg_probe_flag.holr"));

  assert_err "holr neg bad checksum"
    (function Malformed _ -> true | _ -> false)
    (replay_holr_file (fx "neg_bad_checksum.holr"));

  assert_err "holr neg bad fusion sha"
    (function Malformed _ -> true | _ -> false)
    (replay_holr_file (fx "neg_bad_fusion_sha.holr"));

  assert_err "holr neg non-empty EXPECT_AXIOMS"
    (function Claim_mismatch _ -> true | _ -> false)
    (replay_holr_file (fx "neg_expect_axioms_nonempty.holr"));

  assert_err "holr neg dropped ref"
    (function Malformed _ -> true | _ -> false)
    (replay_holr_file (fx "neg_dropped_ref.holr"));

  if Array.length Sys.argv > 2 && Sys.argv.(2) = "--tier0-exports" then
    List.iter (fun kind ->
      let th = replay_holr_file_exn (fx ("tier0_" ^ kind ^ ".holr")) in
      assert_true ("Tier-0 " ^ kind ^ " imports its hypothesis")
        (List.length (hyp th) = 1 && aconv (List.hd (hyp th)) p && aconv (concl th) p);
      let closed = DISCH p th in
      assert_true ("Tier-0 " ^ kind ^ " continues through DISCH")
        (hyp closed = [] && aconv (concl closed) (mk_imp(p,p))))
      ["dag"; "flat"; "frames"];

  (* Verify zero theory mutation across the entire test suite! *)
  assert_true "live types () unchanged" (types () = types_before);
  assert_true "live constants () unchanged" (constants () = consts_before);
  assert_true "live axioms () unchanged" (axioms () = axioms_before);

  Printf.printf "HOLLightTierZeroBridgeTest PASS (%d assertions, zero theory mutation)\n"
    !test_count;;

let () =
  if Array.length Sys.argv < 2 then
    failwith "usage: hol-tier0-bridge-test <fixture-dir>";
  run_suite Sys.argv.(1);;
