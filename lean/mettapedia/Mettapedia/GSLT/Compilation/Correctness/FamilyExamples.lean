module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyImports
public import Mettapedia.GSLT.Compilation.Correctness.ModuleDeclarationExamples
public meta import Mettapedia.GSLT.Compilation.Correctness.ModuleDeclarationExamples

/-!
# Shared and independent imports of judgment families

The two branches receive a single instance of a signature from the first
library. An independent library supplies a second sort. The final rule
uses both branches and the second library, in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyExamples

open ModuleGrammar ModuleGrammar.Notation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

def secondLibrary := include_str "../../../../../../metta/gslt/examples/imported-families/extras.module"

def client := include_str "../../../../../../metta/gslt/examples/imported-families/client.module"

def library (extra user : String) : Option (Files Atom) := do
  let R ← moduleReader
  let lib := [("base.module",Examples.judgmentLibrary), ("extras.module", extra)]
  let [(_,atoms)] ← R.packed ⟨lib,user⟩ 1024 some | none
  return atoms

def valid : Option Bool := do
  let docs ← library secondLibrary client
  let read := Polymorphic.declarations (fun _ => true)
  let result ← read docs
  let wrong ← Examples.other docs
    (client.replace "ready(p), useful(q)" "ready(p), useful(p)")
  let bad ← read wrong
  let repeated ← Examples.other docs
    (client.replace "Left(x) \\/ Right(x)" "Left(M.Base()) \\/ Right(M.Base())")
  return Examples.emit result ==
    [("Start",some ([],[(0,0)])),
     ("See",some ([(0,0)],[(0,0)])),
     ("Init",some ([(0,0),(1,1)],[(0,0)])),
     ("Pick",some ([],[(0,0)])),
     ("Complete",some ([(0,0),(0,0),(0,0)],[(0,0)]))] &&
    (Examples.emit bad).getLast? == some ("Complete",none) && (read repeated).isNone

def shadowed : Option Bool := do
  let docs ← library (secondLibrary.replace "useful" "can") client
  return (Polymorphic.declarations (fun _ => true) docs).isNone

#guard valid == some true
#guard shadowed == some true

end Mettapedia.GSLT.Compilation.Correctness.FamilyExamples
