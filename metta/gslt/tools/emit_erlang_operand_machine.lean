import Mettapedia.GSLT.Compilation.ErlangOperandSendObserver
import Mettapedia.GSLT.LanguageDef.ModuleFormat.GoldCoreSourceLowering
import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics

/-! Compile a selected, source-checked Core Erlang entry under an authored
operand strategy. Prints the starting term and writes an ordinary GSLT module.
Primitive and actor service ports are retained in the emitted language. -/

open Mettapedia.GSLT.Compilation.ErlangOperandMachine
open Mettapedia.GSLT.LanguageDef.ModuleFormat
open Mettapedia.Languages

def main (args : List String) : IO Unit := do
  let (recordSelf?,arguments) ← match args with
    | "--record-sends" :: identity :: more => do
      let some i := identity.toNat? | throw (IO.userError "--record-sends expects a PID number")
      pure (some i,more)
    | more => pure (none,more)
  let strategy :: core :: packet :: output :: entry :: actuals := arguments
    | throw (IO.userError "expected [--record-sends PID] STRATEGY.metta CORE PACKET OUTPUT.module ENTRY [INTEGER ...]")
  if ← (System.FilePath.mk output).pathExists then throw (IO.userError "output already exists")
  let .ok [.expression [.symbol "result",tree,.symbol "nil"]] := MeTTa.PeTTa.SpaceSemantics.readSource (← IO.FS.readFile packet)
    | throw (IO.userError "expected one selected whole-input Core Erlang result")
  let values ← actuals.mapM fun arg => do
    let some n := arg.toInt? | throw (IO.userError s!"integer argument expected: {arg}")
    return Erlang.Value.literal (.integer n)
  let retained ← match GoldCoreSourceLowering.erlang (← IO.FS.readFile core) tree entry values with
    | .error e => throw (IO.userError e)
    | .ok checked => pure checked
  let p := retained.lowered.program
  let l ← match derive (← IO.FS.readFile strategy) p with
    | .error e => throw (IO.userError e)
    | .ok out => pure out
  let start := ErlangCompilation.initial p
  let (machine,initial) := match recordSelf? with
    | none => (l,start)
    | some pid =>
      (Mettapedia.GSLT.Compilation.ErlangOperandSendObserver.install l (some pid),
       Mettapedia.GSLT.Compilation.ErlangOperandSendObserver.initial start)
  IO.FS.writeFile output (Mettapedia.GSLT.LanguageDef.ModuleSource.Printer.print (asModule machine))
  IO.println (Mettapedia.GSLT.LanguageDef.ModuleSource.Printer.pattern [] initial)
