import Mettapedia.GSLT.LanguageDef.IndexedInductiveNaturalMegalodonProfile
import Lean

open Lean Mettapedia.Languages.Megalodon

def main : IO UInt32 := do
  IO.println (Json.mkObj [
    ("profile", Json.str "optional classical natural theory"),
    ("axioms", Json.arr (NaturalTheoryProfile.optionNames.map Json.str).toArray),
    ("parameter", Json.str "niChoose"),
    ("roots", Json.arr (NaturalTheoryProfile.selectedRootNames.map Json.str).toArray),
    ("carrier_meaning", Json.str
      "IndexedInductiveNaturalMegalodonProfile.sourceOptions"),
    ("successor_meaning", Json.str
      "IndexedInductiveNaturalMegalodonProfile.selected_successor_eq"),
    ("zero_meaning", Json.str
      "IndexedInductiveNaturalMegalodonProfile.selected_zero_eq"),
    ("recursion_meaning", Json.str
      "IndexedInductiveNaturalMegalodonProfile.source_recursor_agrees"),
    ("meaning_scope", Json.str
      "authored natural carrier; explicit optional theory assumptions")]).compress
  return 0
