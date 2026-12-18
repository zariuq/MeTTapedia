import Mettapedia.Languages.HOLLight.BooleanFacts
import Mettapedia.GSLT.LanguageDef.IndexedInductiveBooleanHOL
import Lean

open Lean Mettapedia.Languages.HOLLight.BooleanFacts

def main : IO UInt32 := do
  IO.println (Json.mkObj [
    ("facts", .arr ((facts.map fun fact => Json.mkObj [
      ("name", .str (name fact)), ("statement", .str (sequent fact))]).toArray)),
    ("profile", .str "standard"),
    ("authored_meaning", .str "IndexedInductiveBooleanHOL.NativeMeaning.all_models"),
    ("kind", .str "finite Boolean recursion, induction, constructor separation, cases and finiteness")]).compress
  return 0
