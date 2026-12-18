module

import Mettapedia.Tools.Formats.MeTTa.EquationContract
meta import Mettapedia.Tools.Formats.MeTTa.EquationContract
meta import Mettapedia.Tools.Formats.MeTTa.KernelArticle

open Mettapedia.Tools.Formats.MeTTa
open Mettapedia.Validation.MeTTa.Relay.KernelReplay

private def prepare (env : Lean.Environment) : Result (Snapshot KernelArticle.Catalog) :=
  step KernelArticle.reader ⟨{},env⟩ KernelArticle.natural

public def main (args : List String) : IO Unit := do
  let .ok base := basis (← Lean.mkEmptyEnvironment) | throw (IO.userError "basis")
  let .ok initial := prepare base | throw (IO.userError "natural numbers")
  let .ok lifted := withLifts base >>= prepare | throw (IO.userError "lift")
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let request := (Lean.Json.parse line).toOption.bind EquationContract.group
    match request with
    | none => IO.println "Outside"
    | some (none,xs) => for _ in xs do IO.println "Outside"
    | some (some target,xs) =>
      for result in EquationContract.assess initial lifted target xs do
        match result with
        | .ok _ => IO.println "ContractTranslated"
        | .error msg =>
          if args == ["--trace"] then IO.eprintln msg
          IO.println (if msg == "Outside" then "Outside"
            else if msg == "Different" then "Incompatible" else "Unresolved")
    (← IO.getStdout).flush
