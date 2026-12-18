module

import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay

/-!
# Contextual substitutions from an authored module

Two uses of the same captured function supply a different permutation
and different arguments. The proof records both the value at the
binding and the instance at the call. Changing either breaks replay.
-/

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ContextualApplications

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open ModuleGrammar ModuleGrammar.Notation ModuleReplay
open Mettapedia.GSLT.LanguageDef.ModuleSource

def source := include_str "../../../../../metta/gslt/examples/ContextualArguments.module"

def entry : Option Entry := do
  let R ← moduleReader
  let [(_,e)] ← R.entries 2048 ⟨[],source⟩ .nominal | none
  return e

def atom (s : String) := Pattern.apply s []

def head (i : Nat) := Pattern.lambda (some "z") (.lambda (some "w") (.bvar i))

def proof (i : Nat) (bs : Bindings) (actual : Pattern) (reply : Bindings := []) : Witness :=
  .rule i bs [.premiseStep (.rule 0 [("t",actual)] []) actual reply bs]

def calls (e : Entry) : Option (List Bool) := do
  let r ← (TypedOccurrenceReader.read e.language []).toOption
  let site (i : Nat) : Option (Offer r) := do
    if ok : i < e.language.rewrites.length then
      return record r (← (r.propose ⟨i,ok⟩).toOption).val
    else none
  let eq ← site 0
  let swap ← site 1
  let choose ← site 2
  let compose ← site 3
  let applySite ← site 4
  let a := atom "A"
  let b := atom "B"
  let run (s : Pattern) (w : Witness) (who : Offer r) :=
    verifySource r .empty .empty [] (.base "T") (.base "T") s w a e [who,eq] 0
  let exchange (i j k : Nat) :=
    run (.apply "Send" [head i]) (proof 1 [("f",.bvar j)] (.bvar k)) swap
  let select (i : Nat) (v : Pattern) :=
    run (.apply "Run" [head i,a,b]) (proof 2 [("m",a),("n",b),("f",.bvar i)] v [("n",v)]) choose
  let mix (p : Pattern) (i : Nat) :=
    run (.apply "Mix" [.lambda (some "r") p,head i,a,b])
      (proof 3 [("g",.bvar i),("n",b),("m",a),("f",p)] b [("n",b)]) compose
  let localPair (x y : Pattern) := Pattern.apply "Pair" [x,y]
  let under (t : Pattern) := Pattern.apply "Bind" [.lambda (some "y") t]
  let applyAt (Γ : List TypeExpr) (body arg out : Pattern) :=
    let s := Pattern.apply "Call" [.lambda (some "x") body,arg]
    let w := Witness.rule 4 [("a",arg),("f",body)] []
    verifySource r .empty .empty Γ (.base "T") (.base "T") s w out e [applySite] 0
  let dup := localPair (.bvar 0) (.bvar 0)
  let openBody := under (localPair (.bvar 1) (.bvar 0))
  let ambient := [TypeExpr.base "T"]
  return [exchange 0 0 1,exchange 1 1 0,exchange 0 1 1,exchange 0 0 0,
    select 0 b,select 0 a,select 1 a,
    mix (.bvar 0) 0,mix (.bvar 0) 1,mix b 1,mix a 0,
    applyAt [] dup a (localPair a a), applyAt [] dup a (localPair a b),
    applyAt ambient openBody (.bvar 0) openBody,
    applyAt ambient openBody (.bvar 0) (under dup),
    applyAt ambient (.bvar 1) b (.bvar 0)]

#guard (entry.bind calls) == some
  [true,false,false,false,true,false,false,true,false,true,false,
   true,false,true,false,true]

end Mettapedia.Validation.GSLT.ContextualApplications
