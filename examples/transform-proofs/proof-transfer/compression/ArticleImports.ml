(* Observe the typed sequent at the same address Holide gives its declaration. *)
let record_import =
  match Sys.getenv_opt "COURSE_IMPORTS" with
  | None -> (fun _ _ _ _ -> ())
  | Some path ->
      let ch = open_out path in
      let rec ty = function
        | Type.Var v -> v
        | Type.App (k, []) -> k
        | Type.App (k, args) -> "(" ^ String.concat " " (k :: List.map ty args) ^ ")" in
      let var (v, t) = "(" ^ v ^ " : " ^ ty t ^ ")" in
      let rec expr = function
        | Term.Var v -> var v
        | Term.Cst (k, t) -> var (k,t)
        | Term.Lam (v, b) -> "(lambda " ^ var v ^ " " ^ expr b ^ ")"
        | Term.App (f, x) -> "(" ^ expr f ^ " " ^ expr x ^ ")" in
      fun id kind gamma p ->
        Printf.fprintf ch "thm_%d\t%s\t%s |- %s\n%!" id kind
          (String.concat ", " (List.map expr (TermSet.elements gamma))) (expr p)
