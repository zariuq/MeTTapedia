import Mettapedia.Languages.HOLLight.GuardedQuantifierTransport
import Lean

open Lean Mettapedia.Languages.HOLLight.GuardedQuantifierTransport

def main : IO UInt32 := do
  IO.println (Json.mkObj [
    ("facts", .arr ((facts.map fun fact => Json.mkObj [
      ("name", .str (name fact)), ("statement", .str (sequent fact))]).toArray)),
    ("profile", .str "sealed"),
    ("authored_meaning", .str "HOL.GuardedQuantifierTransport.all_models"),
    ("guard_erasure", .str erasedSequent),
    ("kind", .str "guarded universal and existential transport along explicit inverse comparisons")]).compress
  return 0
