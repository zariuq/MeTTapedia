import Mettapedia.Languages.MM0.NaturalRecursion
import Mettapedia.GSLT.LanguageDef.IndexedInductiveNaturalMM0
import Mettapedia.Languages.MM0.HOLTypeDefinitionBoundary
import Lean

open Lean Mettapedia.Languages.MM0

def main : IO UInt32 := do
  let fields : List (String × Json) := [
    ("type_definition_axiom", Json.str HOLTypeDefinitionBoundary.definitionStatement),
    ("authored_meaning", Json.str "IndexedInductiveNaturalMM0.all_models"),
    ("authored_graph_meaning", Json.str "IndexedInductiveNaturalMM0.source_graph_iff"),
    ("authored_selector_meaning", Json.str "IndexedInductiveNaturalMM0.source_selector_agrees"),
    ("meaning_scope", Json.str "standard authored natural interpretation; explicit selection law"),
    ("specification", Json.str NaturalRecursion.specification)] ++
    NaturalCarrier.referenceFields.map
      (fun (entry : String × String) => (entry.1, Json.str entry.2)) ++
    (NaturalType.definitions ++ NaturalRecursion.definitions).map
      (fun (entry : String × HOLSyntaxWire.Wire) => (entry.1 ++ "_body", Json.str entry.2.render)) ++
    (NaturalType.statements ++ NaturalRecursion.statements).map
      (fun (entry : String × String) => (entry.1, Json.str entry.2))
  IO.println (Json.mkObj fields).compress
  return 0
