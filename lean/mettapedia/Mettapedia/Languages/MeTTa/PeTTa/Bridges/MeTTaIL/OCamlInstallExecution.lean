module

public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.OCamlFailureInstall

import all Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.OCamlFailureInstall
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! The actual install source preserves the old plan and runner as an
immutable epoch. Its calls to table extension and fresh runner creation
retain their independent operational contracts.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.OCamlInstallExecution

open Mettapedia.GSLT.LanguageDef CettaWire
open Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open Eval BridgeKit WireKit OCamlControllerSource

def doneRunner (source query states receipts : Term) : Term :=
  .application "ClassMachine" [.symbol "ClassDone", source, query, states, receipts]

def machine (phase : String) (plan standard runner epochs : Term) : Term :=
  .application "MlMachine" [.symbol phase, plan, standard, runner, epochs]

theorem install_returns (state : State) (oldPlan nextPlan standard source query states receipts epochs row fresh : Term)
    (appended : PureReturns runtime [] state
      (apply "gslt:provider-cache:append" [encoded oldPlan, encoded (encodeList id [row])]) state
      (encoded (.application "Some" [nextPlan])))
    (begun : PureReturns runtime [] state
      (apply "gslt:runner:begin" [encoded (.symbol "ClassSearch"), encoded nextPlan, encoded standard, encoded source]) state
      (encoded fresh)) :
    PureReturns runtime [] state
      (apply "gslt:ml:install" [encoded oldPlan, encoded standard, encoded (doneRunner source query states receipts),
        encoded epochs, encoded row]) state
      (encoded (machine "MlRunning" nextPlan standard fresh
        (.application "LCons" [.application "MlEpoch" [oldPlan, doneRunner source query states receipts], epochs]))) := by
  metta_call checked
  metta_eval [appended, begun] with checked unfolding [doneRunner, machine, encodeList]

#print axioms install_returns

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.OCamlInstallExecution

end
