module

import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay
import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation

/-!
# Repeated open captures and mixed substitutions

At two different depths the same binding has different indices. At
one depth two distinct display names can refer to the same binder.
The reader compares the meanings of the captures and returns the
spelling of the first one.
-/

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ScopedInteractions

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open ModuleGrammar ModuleGrammar.Notation ModuleReplay
open Mettapedia.GSLT.LanguageDef.ModuleSource

def source := include_str "../../../../../metta/gslt/examples/ScopedInteractions.module"

def bind (x : String) (p : Pattern) := Pattern.apply "Bind" [.lambda (some x) p]
def ident (x : String) := bind x (.bvar 0)
def pair (p q : Pattern) := Pattern.apply "Pair" [p,q]
def useAt (i : Nat) := Pattern.apply "Use" [.bvar i]

def replay (e : Entry) : Option (List Bool) := do
  let r ← (TypedOccurrenceReader.read e.language []).toOption
  let site (i : Nat) : Option (Offer r) := do
    if ok : i < e.language.rewrites.length then
      return record r (← (r.propose ⟨i,ok⟩).toOption).val
    else none
  let run (s t : Pattern) (w : Witness) (forms : List (Offer r)) :=
    let replayed := checkStep .empty e.language s w == some t
    let issued := verifySource r .empty .empty [] (.base "T") (.base "T") s w t e forms 0
    [replayed,issued]
  let again ← site 0
  let diagonal ← site 1
  let echo ← site 2
  let reply ← site 3
  let dup ← site 4
  let mix ← site 5
  let x := ident "x"
  let y := ident "y"
  let z := bind "z" x
  let moved := bind "z" (bind "x" (.bvar 1))
  let under (hint : String) (i : Nat) :=
    run (bind "z" (pair (.bvar 0) (bind hint (.bvar i)))) (.apply "Done" [])
      (.rule 0 [("p",.bvar 0)] []) [again]
  let same (a b : Pattern) := run (.apply "Same" [a,b]) a (.rule 1 [("p",a)] []) [diagonal]
  let returned (a b : Pattern) :=
    let bs := [("y",b),("x",a)]
    run (.apply "Compare" [a,b]) a
      (.rule 3 bs [.premiseStep (.rule 2 [("p",b)] []) b [("x",b)] bs]) [reply,echo]
  let collect (a b : Pattern) :=
    run (.apply "Collect" [.collection .hashBag [a,b] none]) a (.rule 4 [("p",a)] []) [dup]
  let inner := bind "b" (pair (.bvar 1) (useAt 0))
  let subject := Pattern.apply "Start" [.lambda (some "a") (.apply "Pack"
    [useAt 0,.lambda (some "u") inner])]
  let applyAt (i : Nat) :=
    run subject (bind "a" (bind "b" (pair (useAt i) (useAt 0))))
      (.rule 5 [("f",inner),("y",useAt 0)] []) [mix]
  return (under "w" 1 ++ under "w" 0 ++ under "z" 0 ++ same x y ++ same z moved ++
    returned x y ++ returned z moved ++ collect x y ++ collect z moved ++ applyAt 1 ++ applyAt 0)

def checks : Option (List Bool) := do
  let R ← moduleReader
  let [(_,e)] ← R.entries 2048 ⟨[],source⟩ .nominal | none
  replay e

#guard checks == some ([true,false,false,true,false,true,false,true,false,true,false].flatMap fun b => [b,b])

end Mettapedia.Validation.GSLT.ScopedInteractions
