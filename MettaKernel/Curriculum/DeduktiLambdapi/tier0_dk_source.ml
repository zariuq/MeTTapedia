(* Untrusted source adapter using stock Dedukti's scoped parser. The checker
   selects the supported declaration history. External module references and
   unsupported concrete entries must never be flattened into local constants. *)
open Kernel
open Parsers
let str x = `String x
let form tag fields = `List (str tag :: fields)
let ident x = str (Basic.string_of_ident x)

let rec term md = function
  | Term.Type _ -> form "type" []
  | Term.Kind -> form "kind" []
  | Term.DB (_, _, n) -> form "var" [`Int n]
  | Term.Const (_, name) when Basic.md name = md -> form "con" [ident (Basic.id name)]
  | Term.App (f, x, xs) ->
      List.fold_left (fun f a -> form "app" [f; term md a]) (term md f) (x :: xs)
  | Term.Lam (_, _, Some a, b) -> form "lam" [term md a; term md b]
  | Term.Pi (_, _, a, b) -> form "pi" [term md a; term md b]
  | _ -> failwith "source transport requires local, annotated terms"

let rec plain_pattern = function
  | Rule.Var (_, _, _, []) -> true
  | Rule.Pattern (_, _, args) -> List.for_all plain_pattern args
  | _ -> false

let entry md = function
  | Entry.Decl (_, n, Signature.Public, Signature.Static, a) ->
      form "static" [ident n;term md a]
  | Entry.Decl (_, n, Signature.Public, Signature.Definable Term.Free, a) ->
      form "definable" [ident n;term md a]
  | Entry.Rules (_, rs) ->
      form "rules" (List.map (fun r ->
        if not (List.for_all (fun (_,_,annotation) -> Option.is_none annotation) r.Rule.ctx &&
                plain_pattern r.Rule.pat)
        then failwith "source transport requires unannotated first-order patterns";
        form "rewrite" [`Int (List.length r.Rule.ctx);
                        term md (Rule.pattern_to_term r.Rule.pat);term md r.Rule.rhs]) rs)
  | Entry.Def (_, n, Signature.Public, false, Some a, body) ->
      form "definition" [ident n;term md a;term md body]
  | _ -> failwith "unsupported declaration in source transport"

let () =
  let input = Parser.input_from_file Sys.argv.(1) in
  let md = Parser.md_of_input input in
  let entries = Fun.protect ~finally:(fun () -> Parser.close input) (fun () -> Parser.parse input) in
  Yojson.Basic.to_channel stdout (`List (List.map (entry md) entries)); print_newline ()
