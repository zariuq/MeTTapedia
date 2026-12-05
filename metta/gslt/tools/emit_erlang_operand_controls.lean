import Mettapedia.GSLT.Compilation.ErlangOperandSendObserver

/-! Emit the same three Core Erlang arenas under a caller-supplied operand
strategy. Only the send example uses the acknowledgement observer. It
retains a reversed list of messages and resumes a successful send with the
message itself. The emitted machine leaves the primitive service external.
-/
open Mettapedia.GSLT.Compilation.ErlangOperandMachine
open Mettapedia.GSLT.LanguageDef.ModuleFormat
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.Erlang
open Mettapedia.Languages.Erlang.OperandEvaluationOrder.Controls

def main (args : List String) : IO Unit := do
  let [strategyFile,directory] := args | throw (IO.userError "expected STRATEGY.metta OUTPUT")
  let strategy ← IO.FS.readFile strategyFile
  let dir := System.FilePath.mk directory
  IO.FS.createDirAll dir
  for (name,p,env,logSends) in [("independent",independent,[],false),("faults",competingFaults,[],false),
        ("sends",sends,[Value.pid 7],true)] do
    let .ok l := derive strategy p env.length | throw (IO.userError s!"could not generate {name}")
    let program := if logSends then Mettapedia.GSLT.Compilation.ErlangOperandSendObserver.install l none else l
    let faults := program.validate
    unless faults.isEmpty do throw (IO.userError s!"{name}: {reprStr faults}")
    let start := ErlangCompilation.initial p env
    let initial := if logSends then Mettapedia.GSLT.Compilation.ErlangOperandSendObserver.initial start else start
    IO.FS.writeFile (dir / (name ++ ".module")) (Mettapedia.GSLT.LanguageDef.ModuleSource.Printer.print (asModule program))
    IO.FS.writeFile (dir / (name ++ ".start")) (Mettapedia.GSLT.LanguageDef.ModuleSource.Printer.pattern [] initial)
    IO.println s!"{name}: {p.code.size} arena instructions; {program.rewrites.length} rules"
