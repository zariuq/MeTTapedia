module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceTerms

/-!
# External application and abstraction notation

Use the module lexer for the bodies. The arity of an application
comes from the ordered, distinct formal names actually used. A
binder must leave the sole formal free.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.SuppliedNotation

open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Token)

def text : Atom → Decode String
  | .grounded (.string s) => return s
  | _ => throw "expected a notation string"

def binderCount (x : String) : List String → Option Nat
  | [y] => if x == y then some 0 else none
  | "^" :: "." :: rest => (binderCount x rest).map (·+1)
  | "^" :: b :: "." :: rest =>
    if b == x then none else (binderCount x rest).map (·+1)
  | _ => none

def register (literals : List String) (env : IndexedSource.Notation) (raw : Atom) :
    Decode IndexedSource.Notation := do
  let .expression [.symbol "definition",n,.expression xs,body] := raw
    | throw "expected a notation definition"
  let name ← text n
  let names ← xs.mapM text
  unless names.Nodup && !((env.applications ++ env.abstractions).map Prod.fst).contains name do
    throw "notation uses distinct heads and formals"
  let some input := ContextualLexer.scanner literals (← text body)
    | throw "invalid notation tokens"
  unless input.all (fun t => t.category == "Ident" || t.category == "literal") do
    throw "expected identifiers in the notation"
  let words := input.map Token.spelling
  if let f :: x :: args := names then
    let fields := x :: args
    let application := ["?",f,"["] ++ fields.intersperse "," ++ ["]"]
    if words == application then
      return {env with applications := env.applications ++ [(name,fields.length)]}
  if let [v] := names then
    if let some (k+1) := binderCount v words then
      return {env with abstractions := env.abstractions ++ [(name,k+1)]}
  throw s!"unrecognized application or abstraction at {name}"

def read (rows : List Atom) : Decode (Option IndexedSource.Notation) := do
  if rows.isEmpty then return none
  let some fmt := ModuleGrammar.Notation.readFormat ModuleGrammar.Notation.source
    | throw "module grammar unavailable"
  return some (← rows.foldlM (register fmt.literals) {})

end Mettapedia.GSLT.LanguageDef.ModuleSource.SuppliedNotation
