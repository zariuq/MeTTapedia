import Mettapedia.Languages.HOLLight.NaturalFacts
import Mettapedia.GSLT.LanguageDef.IndexedInductiveNaturalHOL
import Lean

/-! The exact typed statements paired with the authored-carrier interpretation. -/

open Lean Mettapedia.Languages.HOLLight.NaturalFacts

def main : IO UInt32 := do
  IO.println (Json.mkObj [
    ("facts", .arr ((facts.map fun fact => Json.mkObj [
      ("name", .str (name fact)), ("statement", .str (sequent fact))]).toArray)),
    ("profile", .str "standard"),
    ("authored_meaning", .str "IndexedInductiveNaturalHOL.NativeFacts.all_models"),
    ("kind", .str "existential recursion, induction, no-confusion and carrier infinity")]).compress
  return 0
