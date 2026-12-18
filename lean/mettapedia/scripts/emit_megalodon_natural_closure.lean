import Mettapedia.Languages.Megalodon.NaturalClosure
import Mettapedia.Languages.Megalodon.NaturalRecursion
import Mettapedia.Languages.Megalodon.NativeSyntaxWire
import Lean

/-! Exact native syntax expected by the natural-closure replay gate. -/

open Lean Mettapedia.Languages.Megalodon

def main (arguments : List String) : IO UInt32 := do
  if arguments != [] && arguments != ["recursion"] then
    IO.eprintln "Usage: emit_megalodon_natural_closure [recursion]"
    return 2
  let term := fun value => Json.str (NativeSyntaxWire.encodeTm value).render
  let closure := [
    ("definition_name", .str NaturalClosure.closureName),
    ("definition_type", .str (NativeSyntaxWire.encodeTp NaturalClosure.nativeType).render),
    ("definition_body", term NaturalClosure.nativeBody),
    ("naturalClosureZero", term NaturalClosure.nativeZero),
    ("naturalClosureSuccessor", term NaturalClosure.nativeSuccessor),
    ("naturalClosureInduction", term NaturalClosure.nativeInduction)]
  let recursion := if arguments == ["recursion"] then
    [("recursion_name", Json.str NaturalRecursion.recursionName),
     ("recursion_reading", term NaturalRecursion.nativeStatement)] else []
  IO.println (Json.mkObj (closure ++ recursion)).compress
  return 0
