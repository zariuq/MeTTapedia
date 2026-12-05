(* A long closed CONS spine can be defined in chunks. Every chunk is a
   fresh conservative Candle definition. The returned theorem equates the
   original constant to the original, fully expanded right-hand side. *)
let chunk_counter = ref 0;;
let chunk_size = 32;;

let chunk_eq a b =
  let eq = Kernel.mk_const ("=", [(Kernel.call_type_of b, Kernel.mk_vartype "A")]) in
  Kernel.mk_comb (Kernel.mk_comb (eq,a),b);;

let cons_cell t =
  if not (Kernel.is_comb t) then None else
  let (f,tail) = Kernel.dest_comb t in
  if not (Kernel.is_comb f) then None else
  let (c,_) = Kernel.dest_comb f in
  if Kernel.is_const c && fst (Kernel.dest_const c) = "CONS" then Some (f,tail) else None;;

let rec long_spine n t = if n = 0 then true else
  match cons_cell t with None -> false | Some (_,tail) -> long_spine (n-1) tail;;

let rec split_spine n t acc =
  if n = 0 then (acc,t) else
  match cons_cell t with
    None -> (acc,t)
  | Some (f,tail) -> split_spine (n-1) tail (f :: acc);;

let rec wrap_spine fs value eq =
  match fs with
    [] -> (value,eq)
  | f :: rest -> wrap_spine rest (Kernel.mk_comb (f,value))
      (Kernel.MK_COMB (Kernel.REFL f,eq));;

let name_tail value =
  let name = chunk_prefix ^ Int.toString !chunk_counter in
  chunk_counter := !chunk_counter + 1;
  let v = Kernel.mk_var (name,Kernel.call_type_of value) in
  let def = Kernel.new_basic_definition (chunk_eq v value) in
  (fst (Kernel.dest_eq (Kernel.concl def)),def);;

let rec short_spine t =
  let (fs,tail) = split_spine chunk_size t [] in
  match cons_cell tail with
    None -> (t,Kernel.REFL t)
  | Some _ ->
    let (value,expansion) = short_spine tail in
    let (c,def) = name_tail value in
    wrap_spine fs c (Kernel.TRANS def expansion);;

let checked_list_definition eq =
  let (v,t) = Kernel.dest_eq eq in
  if not (long_spine (2 * chunk_size) t) then Kernel.new_basic_definition eq else
  let (short,expand) = short_spine t in
  let defined = Kernel.new_basic_definition (chunk_eq v short) in
  let out = Kernel.TRANS defined expand in
  let (lhs,rhs) = Kernel.dest_eq (Kernel.concl out) in
  if Kernel.hyp out <> [] || rhs <> t ||
     Kernel.dest_const lhs <> Kernel.dest_var v then failwith "incorrect list definition"
  else out;;
