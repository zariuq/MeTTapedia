(* ========================================================================= *)
(* HOLLightTierZeroBridge.ml                                                 *)
(*                                                                           *)
(* Classification: untrusted source adapter / external oracle bridge.        *)
(*                                                                           *)
(* Loadable live HOL Light LCF adapter returning genuine fusion.ml `thm`     *)
(* values from primitive Tier-0 evidence (both HOLR v1 binary proof streams  *)
(* and typed chronological primitive-request DAGs), so callers can continue  *)
(* ordinary LCF proof-building in the same live HOL Light process.           *)
(*                                                                           *)
(* Trust boundary:                                                           *)
(* - Delegates every logical step exclusively to the active fusion.ml kernel *)
(*   (the ten primitive inference rules + checked term/type constructors).   *)
(* - Zero arbitrary axiom, type, constant, or definition declarations        *)
(*   (never invokes new_axiom, new_type, new_constant, new_basic_definition, *)
(*   or new_basic_type_definition).                                          *)
(* - Zero evaluation of untrusted code and zero global mutable state across  *)
(*   calls.                                                                  *)
(*                                                                           *)
(* Compatible with:                                                          *)
(*   1. Live interactive HOL Light (`#use` / `loadt` after `hol.ml`)         *)
(*   2. Compiled HOL Light (`ocamlopt -open Hol_lib ...` with `hol_lib.cmxa`) *)
(*   3. Minimal bare kernel (`lib.ml` + `fusion.ml` without `hol.ml`)        *)
(* ========================================================================= *)

module type Tierzero_bridge_sig = sig
  type claim = term list * term

  type request =
      Req_refl of term
    | Req_trans
    | Req_mk_comb
    | Req_abs of term
    | Req_beta of term
    | Req_assume of term
    | Req_eq_mp
    | Req_deduct_antisym
    | Req_inst_type of (hol_type * hol_type) list
    | Req_inst of (term * term) list

  type node = {
    id : int;
    request : request;
    parents : int list;
    claim : claim option;
  }

  type holr_result = {
    emitted : thm list;
    labeled : (string * thm) list;
    last_thm : thm option;
    records : int;
    checks : int;
  }

  type error =
      Malformed of string
    | Duplicate_node of int
    | Missing_parent of int * int
    | Wrong_arity of int * string * int * int
    | Disallowed_opcode of int * string
    | Kernel_refused of string * string
    | Claim_mismatch of string
    | Missing_root of int

  val pinned_fusion_sha256_hex : string
  val string_of_error : error -> string
  val canonical_type : hol_type -> string
  val canonical_term : term -> string
  val canonical_sequent : thm -> string

  val check_dag_all : node list -> ((int * thm) list, error) result
  val check_dag : node list -> int -> (thm, error) result
  val check_dag_exn : node list -> int -> thm

  val replay_holr_bytes : string -> (holr_result, error) result
  val replay_holr_file : string -> (holr_result, error) result
  val replay_holr_thm : string -> (thm, error) result
  val replay_holr_file_thm : string -> (thm, error) result
  val replay_holr_file_exn : string -> thm
  val replay_holr_label : string -> string -> (thm, error) result
end;;

module Tierzero_bridge : Tierzero_bridge_sig = struct
  type claim = term list * term

  type request =
      Req_refl of term
    | Req_trans
    | Req_mk_comb
    | Req_abs of term
    | Req_beta of term
    | Req_assume of term
    | Req_eq_mp
    | Req_deduct_antisym
    | Req_inst_type of (hol_type * hol_type) list
    | Req_inst of (term * term) list

  type node = {
    id : int;
    request : request;
    parents : int list;
    claim : claim option;
  }

  type holr_result = {
    emitted : thm list;
    labeled : (string * thm) list;
    last_thm : thm option;
    records : int;
    checks : int;
  }

  type error =
      Malformed of string
    | Duplicate_node of int
    | Missing_parent of int * int
    | Wrong_arity of int * string * int * int
    | Disallowed_opcode of int * string
    | Kernel_refused of string * string
    | Claim_mismatch of string
    | Missing_root of int

  exception Bridge_error of error

  let pinned_fusion_sha256_hex =
    "29544be92d9cc1e6b3b59ba5b210604b9a748366a68b3bcdc2619717d68fd98a"

  let pinned_fusion_sha256_raw =
    "\x29\x54\x4b\xe9\x2d\x9c\xc1\xe6\xb3\xb5\x9b\xa5\xb2\x10\x60\x4b\x9a\x74\x83\x66\xa6\x8b\x3b\xcd\xc2\x61\x97\x17\xd6\x8f\xd9\x8a"

  let string_of_error = function
      Malformed msg -> "MALFORMED: " ^ msg
    | Duplicate_node id -> Printf.sprintf "DUPLICATE_NODE: %d" id
    | Missing_parent (nid, pid) ->
        Printf.sprintf "MISSING_PARENT: node %d references unavailable parent %d" nid pid
    | Wrong_arity (nid, rule, expected, actual) ->
        Printf.sprintf "WRONG_ARITY: node %d (%s) expected %d parent(s), got %d"
          nid rule expected actual
    | Disallowed_opcode (op, name) ->
        Printf.sprintf "DISALLOWED_OPCODE: 0x%02x (%s) forbidden in primitive-only bridge"
          op name
    | Kernel_refused (rule, msg) ->
        Printf.sprintf "KERNEL_REFUSED: %s (%s)" rule msg
    | Claim_mismatch msg -> "CLAIM_MISMATCH: " ^ msg
    | Missing_root id -> Printf.sprintf "MISSING_ROOT: %d" id

  (* ----------------------------------------------------------------------- *)
  (* Canonical S-expression printer matching HOLR docs/STREAM.md and CeTTa.  *)
  (* ----------------------------------------------------------------------- *)

  let canon_name s =
    let b = Buffer.create (String.length s + 2) in
    Buffer.add_char b '"';
    String.iter (fun c ->
      let n = Char.code c in
      if c = '"' then Buffer.add_string b "\\\""
      else if c = '\\' then Buffer.add_string b "\\\\"
      else if n >= 0x20 && n <= 0x7e then Buffer.add_char b c
      else Buffer.add_string b (Printf.sprintf "\\x%02x" n)) s;
    Buffer.add_char b '"';
    Buffer.contents b

  let rec write_canon_type b ty =
    if is_vartype ty then begin
      Buffer.add_string b "(V ";
      Buffer.add_string b (canon_name (dest_vartype ty));
      Buffer.add_string b ")"
    end else begin
      let (op, args) = dest_type ty in
      Buffer.add_string b "(T ";
      Buffer.add_string b (canon_name op);
      List.iter (fun a -> Buffer.add_char b ' '; write_canon_type b a) args;
      Buffer.add_string b ")"
    end

  let rec write_canon_term b tm =
    if is_var tm then begin
      let (n, ty) = dest_var tm in
      Buffer.add_string b "(v ";
      Buffer.add_string b (canon_name n);
      Buffer.add_char b ' ';
      write_canon_type b ty;
      Buffer.add_string b ")"
    end else if is_const tm then begin
      let (n, ty) = dest_const tm in
      Buffer.add_string b "(c ";
      Buffer.add_string b (canon_name n);
      Buffer.add_char b ' ';
      write_canon_type b ty;
      Buffer.add_string b ")"
    end else if is_comb tm then begin
      let (f, x) = dest_comb tm in
      Buffer.add_string b "(A ";
      write_canon_term b f;
      Buffer.add_char b ' ';
      write_canon_term b x;
      Buffer.add_string b ")"
    end else begin
      let (v, body) = dest_abs tm in
      Buffer.add_string b "(L ";
      write_canon_term b v;
      Buffer.add_char b ' ';
      write_canon_term b body;
      Buffer.add_string b ")"
    end

  let canonical_type ty =
    let b = Buffer.create 64 in
    write_canon_type b ty;
    Buffer.contents b

  let canonical_term tm =
    let b = Buffer.create 128 in
    write_canon_term b tm;
    Buffer.contents b

  let canonical_sequent th =
    let (hs, c) = dest_thm th in
    let b = Buffer.create 256 in
    Buffer.add_string b "(thm (";
    let first = ref true in
    List.iter (fun h ->
      if not !first then Buffer.add_char b ' ';
      first := false;
      write_canon_term b h) hs;
    Buffer.add_string b ") ";
    write_canon_term b c;
    Buffer.add_string b ")";
    Buffer.contents b

  (* ----------------------------------------------------------------------- *)
  (* Shared primitive inference dispatch (all ten fusion.ml rules).          *)
  (* ----------------------------------------------------------------------- *)

  let request_info = function
      Req_refl _ -> ("REFL", 0)
    | Req_trans -> ("TRANS", 2)
    | Req_mk_comb -> ("MK_COMB", 2)
    | Req_abs _ -> ("ABS", 1)
    | Req_beta _ -> ("BETA", 0)
    | Req_assume _ -> ("ASSUME", 0)
    | Req_eq_mp -> ("EQ_MP", 2)
    | Req_deduct_antisym -> ("DEDUCT_ANTISYM_RULE", 2)
    | Req_inst_type _ -> ("INST_TYPE", 1)
    | Req_inst _ -> ("INST", 1)

  let call_kernel rule f =
    try f ()
    with Failure msg -> raise (Bridge_error (Kernel_refused (rule, msg)))

  let apply_primitive node_id req parent_thms =
    let (rule_name, expected) = request_info req in
    let actual = List.length parent_thms in
    if actual <> expected then
      raise (Bridge_error (Wrong_arity (node_id, rule_name, expected, actual)));
    call_kernel rule_name (fun () ->
      match (req, parent_thms) with
        (Req_refl tm, []) -> REFL tm
      | (Req_trans, [p1; p2]) -> TRANS p1 p2
      | (Req_mk_comb, [p1; p2]) -> MK_COMB (p1, p2)
      | (Req_abs v, [p1]) -> ABS v p1
      | (Req_beta tm, []) -> BETA tm
      | (Req_assume tm, []) -> ASSUME tm
      | (Req_eq_mp, [p1; p2]) -> EQ_MP p1 p2
      | (Req_deduct_antisym, [p1; p2]) -> DEDUCT_ANTISYM_RULE p1 p2
      | (Req_inst_type theta, [p1]) -> INST_TYPE theta p1
      | (Req_inst theta, [p1]) -> INST theta p1
      | _ -> failwith "internal_arity_mismatch")

  let check_claim_exact th (hyps, concl) =
    let (ah, ac) = dest_thm th in
    ah = hyps && ac = concl

  let check_claim_alpha th (hyps, concl) =
    let (ah, ac) = dest_thm th in
    aconv ac concl &&
    List.for_all (fun h -> List.exists (aconv h) hyps) ah &&
    List.for_all (fun h -> List.exists (aconv h) ah) hyps

  (* ----------------------------------------------------------------------- *)
  (* Layer A: Typed chronological primitive-request DAG checker.             *)
  (* ----------------------------------------------------------------------- *)

  let check_dag_all nodes =
    let table = Hashtbl.create (max 16 (List.length nodes)) in
    let rev_out = ref [] in
    try
      List.iter (fun n ->
        if n.id < 0 then
          raise (Bridge_error (Malformed (Printf.sprintf "negative node id %d" n.id)));
        if Hashtbl.mem table n.id then
          raise (Bridge_error (Duplicate_node n.id));
        let parent_thms =
          List.map (fun pid ->
            try Hashtbl.find table pid
            with Not_found -> raise (Bridge_error (Missing_parent (n.id, pid))))
            n.parents in
        let th = apply_primitive n.id n.request parent_thms in
        (match n.claim with
           None -> ()
         | Some cl ->
             if not (check_claim_alpha th cl) then
               raise (Bridge_error
                 (Claim_mismatch (Printf.sprintf "node %d sequent mismatch" n.id))));
        Hashtbl.add table n.id th;
        rev_out := (n.id, th) :: !rev_out) nodes;
      Ok (List.rev !rev_out)
    with Bridge_error e -> Error e

  let check_dag nodes root_id =
    match check_dag_all nodes with
      Error e -> Error e
    | Ok checked ->
        (match List.assoc_opt root_id checked with
           Some th -> Ok th
         | None -> Error (Missing_root root_id))

  let check_dag_exn nodes root_id =
    match check_dag nodes root_id with
      Ok th -> th
    | Error e -> failwith (string_of_error e)

  (* ----------------------------------------------------------------------- *)
  (* Layer B: Primitive-only HOLR v1 stream reader returning live `thm`s.    *)
  (* ----------------------------------------------------------------------- *)

  let fnv_offset = 0xcbf29ce484222325L
  let fnv_prime = 0x100000001b3L

  let fnv_sub h s ofs len =
    let acc = ref h in
    for i = ofs to ofs + len - 1 do
      acc := Int64.logxor !acc (Int64.of_int (Char.code (String.get s i)));
      acc := Int64.mul !acc fnv_prime
    done;
    !acc

  let rec find_tyvar pat = function
      [] -> None
    | (inst, v) :: rest -> if v = pat then Some inst else find_tyvar pat rest

  (* One-way matching of a declared constant's generic type against an instance. *)
  let rec match_const_type pat inst sofar =
    if is_vartype pat then
      (match find_tyvar pat sofar with
         Some prev ->
           if prev = inst then sofar else failwith "const_not_instance"
       | None -> (inst, pat) :: sofar)
    else if is_vartype inst then
      failwith "const_not_instance"
    else
      let (op1, a1) = dest_type pat and (op2, a2) = dest_type inst in
      if op1 <> op2 || List.length a1 <> List.length a2 then
        failwith "const_not_instance"
      else
        List.fold_left2 (fun acc p i -> match_const_type p i acc) sofar a1 a2

  type 'a slot = Live of 'a | Dropped

  let grow_table tbl n default =
    if n < Array.length !tbl then () else begin
      let a = Array.make (max 64 (2 * n + 1)) default in
      Array.blit !tbl 0 a 0 (Array.length !tbl);
      tbl := a
    end

  let max_list = 1 lsl 20
  let max_name = 1 lsl 20

  let holr_op_name = function
      0x01 -> "NAME" | 0x02 -> "TYVAR" | 0x03 -> "TYAPP" | 0x04 -> "VAR"
    | 0x05 -> "CONST" | 0x06 -> "COMB" | 0x07 -> "ABS"
    | 0x10 -> "REFL" | 0x11 -> "TRANS" | 0x12 -> "MK_COMB" | 0x13 -> "ABS_RULE"
    | 0x14 -> "BETA" | 0x15 -> "ASSUME" | 0x16 -> "EQ_MP"
    | 0x17 -> "DEDUCT_ANTISYM_RULE" | 0x18 -> "INST_TYPE" | 0x19 -> "INST"
    | 0x20 -> "NEW_TYPE" | 0x21 -> "NEW_CONSTANT" | 0x22 -> "NEW_AXIOM"
    | 0x23 -> "NEW_DEFINITION" | 0x24 -> "NEW_TYPEDEF" | 0x25 -> "POLICY"
    | 0x30 -> "EXPECT" | 0x31 -> "LABEL" | 0x32 -> "EMIT"
    | 0x33 -> "EXPECT_REFUSED" | 0x34 -> "EXPECT_AXIOMS" | 0x35 -> "EXPECT_ALPHA"
    | 0x40 -> "DROP_TYPE" | 0x41 -> "DROP_TERM" | 0x42 -> "DROP_THM"
    | 0x7f -> "END"
    | _ -> "UNKNOWN"

  let replay_holr_bytes data =
    let len = String.length data in
    let pos = ref 0 in
    let need n =
      if !pos + n > len then raise (Bridge_error (Malformed "truncated")) in
    let get_u8 () =
      need 1;
      let c = Char.code (String.get data !pos) in
      incr pos; c in
    let get_uv () =
      let rec go acc shift =
        let b = get_u8 () in
        let acc = acc lor ((b land 0x7f) lsl shift) in
        if b land 0x80 <> 0 then
          (if shift = 56 then raise (Bridge_error (Malformed "integer"))
           else go acc (shift + 7))
        else if (shift > 0 && b = 0) || acc < 0 then
          raise (Bridge_error (Malformed "integer"))
        else acc in
      go 0 0 in
    let get_bytes n =
      if n < 0 then raise (Bridge_error (Malformed "negative length"));
      need n;
      let s = String.sub data !pos n in
      pos := !pos + n; s in
    let read_list () =
      let c = get_uv () in
      if c > max_list then raise (Bridge_error (Malformed "list limit"));
      List.init c (fun _ -> get_uv ()) in
    let read_pairs () =
      let c = get_uv () in
      if c > max_list then raise (Bridge_error (Malformed "pair list limit"));
      List.init c (fun _ -> let a = get_uv () in let b = get_uv () in (a, b)) in

    let names = ref (Array.make 64 "") in
    let nnames = ref 0 in
    let types_t = ref (Array.make 64 Dropped) in
    let ntypes = ref 0 in
    let terms_t = ref (Array.make 64 Dropped) in
    let nterms = ref 0 in
    let thms_t = ref (Array.make 64 Dropped) in
    let nthms = ref 0 in

    let get_name i =
      if i < 0 || i >= !nnames then
        raise (Bridge_error (Malformed "future name reference"))
      else Array.get !names i in
    let get_slot tbl count kind i =
      if i < 0 || i >= count then
        raise (Bridge_error (Malformed ("future " ^ kind ^ " reference")))
      else
        match Array.get !tbl i with
          Live x -> x
        | Dropped -> raise (Bridge_error (Malformed ("dropped " ^ kind ^ " reference"))) in
    let get_ty i = get_slot types_t !ntypes "type" i in
    let get_tm i = get_slot terms_t !nterms "term" i in
    let get_th i = get_slot thms_t !nthms "theorem" i in
    let drop_slot tbl count kind i =
      if i < 0 || i >= count then
        raise (Bridge_error (Malformed ("future " ^ kind ^ " reference")))
      else
        match Array.get !tbl i with
          Dropped -> raise (Bridge_error (Malformed ("dropped " ^ kind ^ " reference")))
        | Live _ -> Array.set !tbl i Dropped in
    let put_name s =
      grow_table names !nnames "";
      Array.set !names !nnames s;
      incr nnames in
    let put_ty x =
      grow_table types_t !ntypes Dropped;
      Array.set !types_t !ntypes (Live x);
      incr ntypes in
    let put_tm x =
      grow_table terms_t !nterms Dropped;
      Array.set !terms_t !nterms (Live x);
      incr nterms in
    let put_th x =
      grow_table thms_t !nthms Dropped;
      Array.set !thms_t !nthms (Live x);
      incr nthms in

    let records = ref 0 in
    let checks = ref 0 in
    let rev_emitted = ref [] in
    let rev_labeled = ref [] in
    let last_thm = ref None in

    try
      if get_bytes 8 <> "HOLRPLY1" then
        raise (Bridge_error (Malformed "magic"));
      if get_bytes 32 <> pinned_fusion_sha256_raw then
        raise (Bridge_error (Malformed "fusion.ml digest mismatch"));
      if get_uv () <> 1 then
        raise (Bridge_error (Malformed "unsupported version"));
      if get_uv () <> 0 then
        raise (Bridge_error (Malformed "unsupported profile"));
      let policy = get_uv () in
      if policy < 0 || policy > 2 then
        raise (Bridge_error (Malformed "invalid header policy"));
      let flags = get_uv () in
      if flags <> 0 then
        raise (Bridge_error (Malformed "probe/non-zero flags not accepted as live proof"));

      let fnv = ref (fnv_sub fnv_offset data 0 !pos) in
      let done_flag = ref false in
      while not !done_flag do
        if !pos >= len then
          raise (Bridge_error (Malformed "missing END record"));
        let start = !pos in
        let op = get_u8 () in
        if op = 0x7f then begin
          let count = get_uv () in
          let sum = get_bytes 8 in
          let expected_sum = ref 0L in
          for i = 7 downto 0 do
            expected_sum :=
              Int64.logor (Int64.shift_left !expected_sum 8)
                (Int64.of_int (Char.code (String.get sum i)))
          done;
          if count <> !records then
            raise (Bridge_error (Malformed "END record count mismatch"));
          if !expected_sum <> !fnv then
            raise (Bridge_error (Malformed "END checksum mismatch"));
          if !pos <> len then
            raise (Bridge_error (Malformed "trailing bytes after END"));
          done_flag := true
        end else begin
          let rec_idx = !records in
          (match op with
             0x01 ->
               let n = get_uv () in
               if n > max_name then raise (Bridge_error (Malformed "name limit"));
               put_name (get_bytes n)
           | 0x02 ->
               let n = get_uv () in
               let t = call_kernel "TYVAR" (fun () -> mk_vartype (get_name n)) in
               put_ty t
           | 0x03 ->
               let n = get_uv () in
               let args = read_list () in
               let tys = List.map get_ty args in
               let t = call_kernel "TYAPP" (fun () -> mk_type (get_name n, tys)) in
               put_ty t
           | 0x04 ->
               let n = get_uv () in
               let y = get_uv () in
               let ty = get_ty y in
               let t = call_kernel "VAR" (fun () -> mk_var (get_name n, ty)) in
               put_tm t
           | 0x05 ->
               let n = get_uv () in
               let y = get_uv () in
               let inst = get_ty y in
               let cname = get_name n in
               let t = call_kernel "CONST" (fun () ->
                 let gen = get_const_type cname in
                 let theta = match_const_type gen inst [] in
                 let c = mk_const (cname, theta) in
                 if type_of c <> inst then failwith "const_not_instance" else c) in
               put_tm t
           | 0x06 ->
               let a = get_uv () in
               let b = get_uv () in
               let f = get_tm a and x = get_tm b in
               let t = call_kernel "COMB" (fun () -> mk_comb (f, x)) in
               put_tm t
           | 0x07 ->
               let a = get_uv () in
               let b = get_uv () in
               let v = get_tm a and body = get_tm b in
               let t = call_kernel "ABS" (fun () -> mk_abs (v, body)) in
               put_tm t
           | 0x10 ->
               let a = get_uv () in
               let r = apply_primitive rec_idx (Req_refl (get_tm a)) [] in
               put_th r; last_thm := Some r
           | 0x11 ->
               let a = get_uv () in
               let b = get_uv () in
               let r = apply_primitive rec_idx Req_trans [get_th a; get_th b] in
               put_th r; last_thm := Some r
           | 0x12 ->
               let a = get_uv () in
               let b = get_uv () in
               let r = apply_primitive rec_idx Req_mk_comb [get_th a; get_th b] in
               put_th r; last_thm := Some r
           | 0x13 ->
               let v = get_uv () in
               let a = get_uv () in
               let r = apply_primitive rec_idx (Req_abs (get_tm v)) [get_th a] in
               put_th r; last_thm := Some r
           | 0x14 ->
               let a = get_uv () in
               let r = apply_primitive rec_idx (Req_beta (get_tm a)) [] in
               put_th r; last_thm := Some r
           | 0x15 ->
               let a = get_uv () in
               let r = apply_primitive rec_idx (Req_assume (get_tm a)) [] in
               put_th r; last_thm := Some r
           | 0x16 ->
               let a = get_uv () in
               let b = get_uv () in
               let r = apply_primitive rec_idx Req_eq_mp [get_th a; get_th b] in
               put_th r; last_thm := Some r
           | 0x17 ->
               let a = get_uv () in
               let b = get_uv () in
               let r = apply_primitive rec_idx Req_deduct_antisym [get_th a; get_th b] in
               put_th r; last_thm := Some r
           | 0x18 ->
               let ps = read_pairs () in
               let a = get_uv () in
               let theta = List.map (fun (x, y) -> (get_ty x, get_ty y)) ps in
               let r = apply_primitive rec_idx (Req_inst_type theta) [get_th a] in
               put_th r; last_thm := Some r
           | 0x19 ->
               let ps = read_pairs () in
               let a = get_uv () in
               let theta = List.map (fun (x, y) -> (get_tm x, get_tm y)) ps in
               let r = apply_primitive rec_idx (Req_inst theta) [get_th a] in
               put_th r; last_thm := Some r
           | 0x20 | 0x21 | 0x22 | 0x23 | 0x24 | 0x33 ->
               raise (Bridge_error (Disallowed_opcode (op, holr_op_name op)))
           | 0x25 ->
               let p = get_uv () in
               if p < 0 || p > 2 then
                 raise (Bridge_error (Malformed "invalid POLICY operand"))
           | 0x30 ->
               let h = get_uv () in
               let hs = read_list () in
               let c = get_uv () in
               let th = get_th h in
               let hyps = List.map get_tm hs and concl = get_tm c in
               incr checks;
               if not (check_claim_exact th (hyps, concl)) then
                 raise (Bridge_error
                   (Claim_mismatch (Printf.sprintf "EXPECT failed at record %d" rec_idx)))
           | 0x35 ->
               let h = get_uv () in
               let hs = read_list () in
               let c = get_uv () in
               let th = get_th h in
               let hyps = List.map get_tm hs and concl = get_tm c in
               incr checks;
               if not (check_claim_alpha th (hyps, concl)) then
                 raise (Bridge_error
                   (Claim_mismatch (Printf.sprintf "EXPECT_ALPHA failed at record %d" rec_idx)))
           | 0x31 ->
               let h = get_uv () in
               let n = get_uv () in
               let th = get_th h in
               let lbl = get_name n in
               rev_labeled := (lbl, th) :: !rev_labeled
           | 0x32 ->
               let h = get_uv () in
               let th = get_th h in
               rev_emitted := th :: !rev_emitted
           | 0x34 ->
               let h = get_uv () in
               let xs = read_list () in
               ignore (get_th h);
               List.iter (fun x -> ignore (get_th x)) xs;
               incr checks;
               if xs <> [] then
                 raise (Bridge_error
                   (Claim_mismatch
                     (Printf.sprintf "EXPECT_AXIOMS non-empty at record %d" rec_idx)))
           | 0x40 -> drop_slot types_t !ntypes "type" (get_uv ())
           | 0x41 -> drop_slot terms_t !nterms "term" (get_uv ())
           | 0x42 -> drop_slot thms_t !nthms "theorem" (get_uv ())
           | _ ->
               raise (Bridge_error
                 (Malformed (Printf.sprintf "unknown opcode 0x%02x" op))));
          fnv := fnv_sub !fnv data start (!pos - start);
          incr records
        end
      done;
      Ok {
        emitted = List.rev !rev_emitted;
        labeled = List.rev !rev_labeled;
        last_thm = !last_thm;
        records = !records;
        checks = !checks;
      }
    with Bridge_error e -> Error e

  let read_file_bytes path =
    let ic = open_in_bin path in
    try
      let n = in_channel_length ic in
      let s = really_input_string ic n in
      close_in ic;
      s
    with exn ->
      close_in_noerr ic;
      raise exn

  let replay_holr_file path =
    try replay_holr_bytes (read_file_bytes path)
    with Sys_error msg -> Error (Malformed ("io: " ^ msg))

  let replay_holr_thm data =
    match replay_holr_bytes data with
      Error e -> Error e
    | Ok r ->
        (match r.emitted with
           [th] -> Ok th
         | [] -> Error (Malformed "HOLR stream emitted no theorems")
         | _ -> Error (Malformed "HOLR stream emitted multiple theorems; use replay_holr_bytes"))

  let replay_holr_file_thm path =
    match replay_holr_file path with
      Error e -> Error e
    | Ok r ->
        (match r.emitted with
           [th] -> Ok th
         | [] -> Error (Malformed "HOLR stream emitted no theorems")
         | _ -> Error (Malformed "HOLR stream emitted multiple theorems; use replay_holr_file"))

  let replay_holr_file_exn path =
    match replay_holr_file_thm path with
      Ok th -> th
    | Error e -> failwith (string_of_error e)

  let replay_holr_label data label_name =
    match replay_holr_bytes data with
      Error e -> Error e
    | Ok r ->
        (match List.assoc_opt label_name r.labeled with
           Some th -> Ok th
         | None -> Error (Malformed ("missing HOLR label: " ^ label_name)))
end;;
