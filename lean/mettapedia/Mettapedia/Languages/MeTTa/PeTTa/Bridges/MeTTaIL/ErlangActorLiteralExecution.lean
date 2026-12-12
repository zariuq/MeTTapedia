module

public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.ErlangControllerSource
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangProgramCompilation
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.BridgeEval
public meta import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.ErlangControllerSource
-- decide evaluates runner proof-head names with String.startsWith (string slicing and patterns)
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
-- decide_cbv reduces Nat.repr in encoded nibble names
import all Init.Data.Repr

/-! The actual actor library supplies the undefined atom used by an empty
peek reply. The value agrees with the independent Erlang literal encoder;
it is neither an unresolved call nor a fixture-provided definition. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.ErlangActorLiteralExecution

open Mettapedia.GSLT.LanguageDef CettaWire ModuleFormat
open Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open Eval BridgeKit WireKit ErlangControllerSource

theorem undefined_returns (state : State) :
    PureReturns runtime [] state (apply "gslt:er-actor:undefined" []) state
      (encoded (InferenceCettaWire.encodePattern (ErlangCompilation.literal (.atom "undefined")))) := by
  metta_call actor_checked
  apply data_returns _ _ _ _ _ (by decide +kernel)
  decide_cbv

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.ErlangActorLiteralExecution
