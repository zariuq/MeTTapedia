import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler

/-! Emit the Datalog grammar and execution contract as data. The implementation
is the MeTTa compiler shipped beside the module. -/

open Mettapedia.GSLT.LanguageDef CettaWire
open Mettapedia.GSLT.LanguageDef.ModuleFormat
open Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL

private def compiler : Value := .record [
  ("kind", .string "metta-v1"),
  ("engine", .string "transform-calculus"),
  ("definitions", .string "(= (d0:separator) \":\")\n"),
  ("libraries", .string "datalog/reader.metta datalog/static.metta datalog/theory.metta datalog/compiler.metta datalog/binding.metta"),
  ("read", .string "d0:compiler-read"), ("inputs", .string "d0:compiler-inputs"),
  ("prepare", .string "d0:compiler-prepare"), ("observe", .string "d0:compiler-observe"),
  ("namespaceSeparator", .string ":")]

private def packageText : Except String String := do
  let bound ← DatalogRuntimeCompiler.components
  let envelope : RawModule := ⟨"Datalog", [], [
    ⟨"syntax", bound.sourceSyntax⟩, ⟨"parserPlan", bound.parserPlan⟩, ⟨"core", bound.core⟩,
    ⟨"compiler", compiler⟩, ⟨"execution", bound.execution⟩,
    ⟨"regions", .record [("preferredRawFenceDepth", .integer 1)]⟩]⟩
  let some checked := decode? upstreamLimits (encodeRaw envelope) | .error "invalid package envelope"
  return "(module:document " ++ CettaWireData.render (Value.Wire.encode (encodeRaw checked.val)) ++ ")"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the output path")
  match packageText with
  | .error reason => throw (IO.userError reason)
  | .ok text => IO.FS.writeFile path text
