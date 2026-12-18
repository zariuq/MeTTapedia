module

import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay

/-!
# Applying a known head to the arguments of a reply

A caller can test an answer with a known function. It may pass the same
bound variable twice. A second field of the answer can introduce a
binding independently of that check.
-/

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReturnArguments

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open ModuleGrammar ModuleReplay
open Mettapedia.GSLT.LanguageDef.ModuleSource

def source := include_str "../../../../../metta/gslt/examples/ReturnArguments.module"

def entry : Option Entry := do
  let [(_,e)] ← Notation.reader.entries 1024 ⟨[],source⟩ .nominal | none
  return e

def check (e : Entry) : Option (List Bool) := do
  let r ← (TypedOccurrenceReader.read e.language []).toOption
  let site (i : Nat) : Option (Offer r) := do
    if ok : i < e.language.rewrites.length then
      return record r (← (r.propose ⟨i,ok⟩).toOption).val
    else none
  let echo ← site 0
  let applied ← site 1
  let diagonal ← site 2
  let mixed ← site 3
  let a := Pattern.apply "A" []
  let b := Pattern.apply "B" []
  let call (i : Nat) (bs : Bindings) (actual : Pattern) (reply final : Bindings) : Witness :=
    .rule i bs [.premiseStep (.rule 0 [("t",actual)] []) actual reply final]
  let replay (s : Pattern) (w : Witness) (who : Offer r) :=
    verifySource r .empty .empty [] (.base "T") (.base "T") s w a e [who,echo] 0
  let constant (body arg out : Pattern) :=
    let subject := Pattern.apply "Check" [.lambda (some "u") body,arg,out]
    let bs := [("a",arg),("b",out),("f",body)]
    replay subject (call 1 bs out [("f",body)] bs) applied
  let diag (body actual : Pattern) :=
    let subject := Pattern.apply "Project" [.lambda (some "x") (.lambda (some "y") body)]
    let bs := [("f",body)]
    replay subject (call 2 bs actual bs bs) diagonal
  let both (body out c : Pattern) :=
    let subject := Pattern.apply "CheckBoth" [.lambda (some "u") body,a,out]
    let bs := [("a",a),("b",out),("f",body)]
    let returned := Pattern.apply "Pair" [out,a]
    let captured := [("c",c),("f",body)]
    replay subject (call 3 bs returned captured (("c",c)::bs)) mixed
  return [constant (.bvar 0) a a,constant (.bvar 0) a b,constant b a b,
    diag (.bvar 0) (.bvar 0),diag (.bvar 1) (.bvar 0),diag a (.bvar 0),diag (.bvar 0) a,
    both (.bvar 0) a a,both (.bvar 0) b a,both (.bvar 0) a b,both b b a]

#guard entry.bind check == some [true,false,true,true,true,false,false,true,false,false,true]

end Mettapedia.Validation.GSLT.ReturnArguments
