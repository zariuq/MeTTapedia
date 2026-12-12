module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIRClosureWire
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIRClosureWire
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIRClosureWire
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.BridgeEval
import all Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.BridgeEval
public meta import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.BridgeEval
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.SnapshotClosureSource
import all Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.SnapshotClosureSource
public meta import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.SnapshotClosureSource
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

@[expose] public section

/-! The snapshot library is ordinary MeTTa loaded over the common runtime.
Its source is retained verbatim. Local execution lemmas concern that source,
not a second implementation of the loop. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.SnapshotClosureExecution

open Mettapedia.GSLT.LanguageDef CettaWire
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open Eval BridgeKit WireKit

def library : Library := ⟨CompleteEmission.runtime,source.program,["gslt:snapshot:"]⟩
def runtime := library.runtime

theorem checked : library.check = true := by decide +kernel

def factsTerm (facts : List Pattern) : Term := encodeList InferenceCettaWire.encodePattern facts
def rowsTerm (relation : String) (facts : List Pattern) : Term :=
  encodeList PremiseOperationsExecution.GeneralExecution.providerRowTerm
    (facts.map fun fact => ⟨relation,[fact]⟩)

theorem rows_returns (state : State) (relation : String) : ∀ facts : List Pattern,
    PureReturns runtime [] state (apply "gslt:snapshot:rows" [encoded (.string relation),encoded (factsTerm facts)])
      state (encoded (rowsTerm relation facts)) := by
  intro facts
  induction facts with
  | nil =>
    metta_call checked
    metta_eval with checked unfolding [factsTerm,rowsTerm,PremiseOperationsExecution.GeneralExecution.providerRowTerm,
      PremiseOperationsExecution.GeneralExecution.Base.patternsTerm,InferenceCettaWire.encodePatterns]
  | cons fact rest ih =>
    metta_call checked
    metta_eval [ih] with checked unfolding [factsTerm,rowsTerm,PremiseOperationsExecution.GeneralExecution.providerRowTerm,
      PremiseOperationsExecution.GeneralExecution.Base.patternsTerm,InferenceCettaWire.encodePatterns]

#print axioms checked
#print axioms rows_returns

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.SnapshotClosureExecution

end
