module

public import Mettapedia.Validation.GSLT.FormationProfiles
meta import Mettapedia.Validation.GSLT.FormationProfiles

/-!
# An object operation with the spelling of a universe

The declaration of the family Type receives a generated universe.
The constructor Type inhabits that family. The displayed object in
the conclusion is the constructor. An otherwise identical telescope
containing an explicit reference retains its authored interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationProfiles.Scopes

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ModuleGrammar (Files)
open LbnfDecode (Decode)
open LanguageDef.LF (Srt)
open LanguageDef.LFProfile (ProductRule Profile typeTypeType typeKindKind kindKindKind)
open FormationLaws.Transport (Stage Plan Arrow Certified)
open FormationLaws.Patterns.Closed (Proposal)
open Compilation.Correctness.DependentJudgments
open Mettapedia.Validation.GSLT.DependentJudgments (allowance leaf)

def shadow := r#"
Module Scopes {
  Theory Visible() {
    Types { Type; Data; }
    Terms {
      Type . |- "type" : Type;
      Box . value:Type |- "box" value : Data;
    }
    Judgments { mark(Type); }
    Inferences { Mark . |- mark("Type"); }
  }
  theory Visible()
}
"#

def inspect (files : Files Atom) : Decode Bool := do
  let r ← SharedJudgments.read files
  let L := r.language
  let fuel := allowance L.entry
  let some e := propose L.entry fuel L.declarations | throw "ill-formed declarations"
  let [t] := named L fuel "Mark" .nil [] [] | throw "no typed object citation"
  let symbols := L.entry.symbols
  let [ty,_,op,_] := symbols | throw "unexpected namespace"
  let generated := ConstructorNames.key symbols ty
  let operation := ConstructorNames.key symbols op
  let explicit := {ty with active.origin := .authored}
  let some before := ConstructorNames.profile symbols ty.active | throw "missing carrier"
  let some after := ConstructorNames.profile symbols explicit.active | throw "missing written sort"
  let some result := ConstructorNames.profile symbols op.active | throw "missing object"
  return generated == Lean.Name.str (Lean.Name.mkSimple "Sort") "Type" &&
    operation == Lean.Name.mkSimple "Type" &&
    (match before.type with | .head _ => true | _ => false) &&
    after.type == .const generated && result.type == .const generated &&
    (ConstructorNames.interpret symbols ty explicit).isNone &&
    r.replay r.empty (use ⟨"mark",[atom "Type"]⟩) e (leaf L t) &&
    !r.replay r.empty (use ⟨"mark",[atom "Data"]⟩) e (leaf L t)

def verify : Decode Bool := do
  let trees ← AuthoredMotion.chart shadow
  return !(trees.isEmpty) && (← trees.mapM inspect).all id

#guard verify.toOption == some true

end Mettapedia.Validation.GSLT.FormationProfiles.Scopes
