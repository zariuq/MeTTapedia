(* Check the linked Mathdata object independently of the source printer.
   No signatures, axioms or successful external lookups are available. *)
open Mathdata

(* Terms and proofs with named variables. d counts the term variables around a place, h the hypotheses. *)
let var l d = DB(d-l-1)
let lam a b d = Lam(a, b (var d) (d+1))
let all a b d = All(a, b (var d) (d+1))
let app f x d = Ap(f d, x d)
let imp p q d = Imp(p d, q d)
let fix a b d h = TLam(a, b (var d) (d+1) h)
let assume p b d h = PLam(p d, b (fun _ now -> Hyp(now-h-1)) d (h+1))
let at q t d h = PTmAp(q d h, t d)
let mp q r d h = PPfAp(q d h, r d h)

let set = Ar(Prop,Prop)
let bot = all Prop (fun p -> p)
let top = all Prop (fun p -> imp p p)
let id a = lam a (fun x -> x)

(* This must return t. Omitting substitution through TTpLam instead
   exposes the innermost variable in the caller's context. *)
let through a t d = TTpAp(Ap(Lam(a,TTpLam(DB 0)), t d), Prop)

(* A stale DB 0 would let a proof use y : b as an argument of S : a -> prop. *)
let cast a b t =
  fix (Ar(a,Prop)) (fun s -> assume (all a (fun x -> app s x)) (fun h -> fix b (fun _ -> at h (through a t))))

(* Cantor's theorem: a map i from sets into prop has no inverse j. *)
let into = Ar(set,Prop)
let back = Ar(Prop,set)
let inverse i j = all set (fun f -> all into (fun k -> imp (app k f) (app k (app j (app i f)))))
let cantor =
  fix into (fun i -> fix back (fun j -> assume (inverse i j) (fun h ->
    let diagonal = lam Prop (fun x -> imp (app (app j x) x) bot) in
    let c = app i diagonal in
    let no = imp (app (app j c) c) bot in
    let yes_if_no = at (at h diagonal) (lam set (fun g -> app g c)) in
    let no_if_not_no = at (at h diagonal) (lam set (fun g -> imp (app g c) bot)) in
    let is_no = mp no_if_not_no (assume no (fun n -> mp n (mp yes_if_no n))) in
    mp is_no (mp yes_if_no is_no))))

(* Attempt to transport the statement to endomaps by the invalid cast. *)
let same = Ar(set,set)
let for_same =
  fix (Ar(into,Ar(back,Prop))) (fun s -> assume (all into (fun i -> all back (fun j -> app (app s i) j))) (fun h ->
    let half = fix same (fun j -> fix into (fun i ->
      at (mp (at (cast back same (lam Prop (fun _ -> id Prop))) (app s i)) (at h i)) j)) in
    fix same (fun j -> fix same (fun _ -> at (at half j) (through into (lam set (fun _ -> bot)))))))

(* Instantiating that attempted transport twice at identity would give False. *)
let absurd =
  mp (at (at (mp (at for_same (lam into (fun i -> lam back (fun j -> imp (inverse i j) bot)))) cantor) (id set)) (id set))
     (fix set (fun f -> fix into (fun k -> assume (app k f) (fun h -> h))))

let failures = ref []
let check name expected claim proof =
  reset_resource_limits ();
  let actual =
    try
      ignore (check_doc (fun _ _ _ -> false) (fun _ _ -> false)
                None ([],[]) [DocPfOf(claim, proof)]);
      true
    with CheckingFailure -> false
  in
  if actual <> expected then failures := name :: !failures

let () =
  let identity = fix Prop (fun p -> assume p (fun h -> h)) in
  check "identity" true (top 0) (identity 0 0);
  check "type abstraction" true (imp top top 0) (at identity (through Prop top) 0 0);
  check "capture by a term binder" false (top 0)
    (fix Prop (fun _ -> at identity (through Prop bot)) 0 0);
  (* The replacement contains the outer type variable. Instantiating the
     inner type binder with Prop must leave the outer variable untouched. *)
  let a = TpVar 0 in
  let aa = Ar(a,a) in
  let pred t = All(Ar(aa,Prop),Ap(DB 0,t)) in
  let at_a = pred (id a 0) in
  let through_b = pred (through aa (id a) 0) in
  check "capture by a type binder" true (TTpAll (Imp(at_a,at_a)))
    (PTpLam (PTmAp(identity 0 0, through_b)));
  check "diagonal" true (all into (fun i -> all back (fun j -> imp (inverse i j) bot)) 0)
    (cantor 0 0);
  check "false" false (bot 0) (absurd 0 0);
  match List.rev !failures with
  | [] -> print_endline "PASS: six Mathdata substitution controls"
  | failed -> failwith ("Unexpected Mathdata verdicts: " ^ String.concat ", " failed)

(* The public checker permits a quantified proposition only as a prefix.
   Exercise substitution and the free-variable test on the full syntax
   using the identical source under a test-local module name. *)
let () =
  let open Internal_mathdata in
  reset_resource_limits ();
  let check label test = if not test then failwith ("Mathdata scope: " ^ label) in
  let closed = Lam(TpVar 0,DB 0) in
  let open_arg = Lam(TpVar 0,DB 1) in
  check "type application" (tmsubst (TTpAp(DB 0,Prop)) 0 closed = TTpAp(closed,Prop));
  check "type abstraction" (tmsubst (TTpLam(DB 0)) 0 closed = TTpLam(Lam(TpVar 1, DB 0)));
  check "quantifier" (tmsubst (TTpAll(DB 0)) 0 closed = TTpAll(Lam(TpVar 1, DB 0)));
  check "mixed binders" (tmsubst (TTpLam(TTpAll(Lam(Prop,DB 1)))) 0 open_arg =
                         TTpLam(TTpAll(Lam(Prop,Lam(TpVar 2,DB 2)))));
  check "outer index" (tmsubst (TTpLam(DB 1)) 0 closed = TTpLam(DB 0));
  check "free under application" (free_in_tm_p (TTpAp(DB 0,Prop)) 0);
  check "free under abstraction" (free_in_tm_p (TTpLam(DB 0)) 0);
  check "free under quantifier" (free_in_tm_p (TTpAll(DB 0)) 0);
  check "bound" (not (free_in_tm_p (TTpLam(Lam(Prop,DB 0))) 0));
  print_endline "PASS: nine Mathdata scope controls"
