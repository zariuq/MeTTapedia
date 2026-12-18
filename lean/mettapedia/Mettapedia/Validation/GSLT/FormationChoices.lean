module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay
public import Mettapedia.GSLT.Compilation.Correctness.FormationChoices
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
meta import Mettapedia.GSLT.Compilation.Correctness.FormationChoices

/-!
# Alternative typed readings of actual source declarations

An identity carries a single free name. The domain can vary, and the
two occurrences of the name always share it. A bare literal has a
separate choice of carrier at each written position.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Mettapedia.Validation.GSLT.FormationChoices

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef
open ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationChoices

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/FormationAlternatives.module"
end

def entry (name : String) : Option ModuleGrammar.Entry :=
  let m := {FormationAlternatives.module with entry := some ([name],[])}
  ModuleGrammar.Entry.choose ⟨[],⟨m,[]⟩⟩ .nominal

def results (name : String) (n : Nat) (source : Bool := true) :
    Option (List (String × TypeExpr × TypeExpr)) := do
  let e ← entry name
  let r ← (TypedOccurrenceReader.read e.language []).toOption
  let some i := (List.finRange e.language.rewrites.length).head? | none
  let sites := if source then authored r e i n else stage r i n
  return sites.map fun (s : r.Selection) =>
    (s.result.source.name, s.result.formation.input, s.result.formation.output)

def x := TypeExpr.base "X"
def y := TypeExpr.base "Y"
def raw := TypeExpr.collection .hashBag (.base "Item")

def independent (name : String) :=
  [raw,x,y].flatMap fun b => [raw,x,y].map fun a => (name,a,b)

#guard results "Values" 0 == some [("Identity",x,x),("Identity",y,y)]
#guard results "Collections" 0 == some (independent "Retain")
#guard results "Named" 0 false == some (independent "Chosen")
#guard results "Named" 0 == some [("Chosen",x,x)]

/-- A new higher-order instance occurs at the next stage. The two
positions of the shared variable still have the same sort. -/
def extension (values : List (String × TypeExpr × TypeExpr)) :=
  values.contains ("Identity",.arrow x y,.arrow x y) &&
    values.all (fun (_,a,b) => a == b)

#guard (results "Values" 1).any extension

def fields : Option (List (String × TypedOccurrences.Context)) := do
  let e ← entry "Functions"
  let r ← (TypedOccurrenceReader.read e.language []).toOption
  return (List.finRange e.language.rewrites.length).flatMap fun i =>
    (authored r e i 0).map fun (s : r.Selection) =>
      (s.result.source.name, s.result.formation.locals)

def occurrences : Option (List (Option (List (String × List TypeExpr)))) := do
  let e ← entry "Functions"
  return e.language.rewrites.map (fun r => r.bindings.map (·.dependencies))

#guard fields == some [
  ("Whole", [("f",[],.arrow x y)]),
  ("Capture", [("f",[x],.arrow x y)]),
  ("Together", [("f",[],.arrow x y),("g",[x],x)]),
  ("Once", [("f",[x],.arrow x y)])]

#guard occurrences == some [none,none,some [("f",[]),("g",[x])],some [("f",[x])]]

/-- The same projected rule and the same raw witness at an explicitly
named literal. The source reader checks the written choice, too. -/
def replay (name : String) : Option (List (Bool × Bool)) := do
  let e ← entry name
  let r ← (TypedOccurrenceReader.read e.language []).toOption
  let some i := (List.finRange e.language.rewrites.length).head? | none
  let p := Pattern.collection .hashBag [.apply "Seed" []] none
  let w := ReferenceStep.Witness.rule 0 [] []
  return (stage r i 0).map fun (s : r.Selection) =>
    let f := s.result.formation
    let ids := [ModuleReplay.record r s]
    let core := ModuleReplay.verify r .empty .empty [] f.input f.output p w p ids 0
    let source := ModuleReplay.verifySource r .empty .empty [] f.input f.output p w p e ids 0
    (core,source)

#guard replay "Collections" == some (List.replicate 9 (true,true))
#guard replay "Named" == some (List.replicate 4 (true,false) ++ [(true,true)] ++
  List.replicate 4 (true,false))



end Mettapedia.Validation.GSLT.FormationChoices
