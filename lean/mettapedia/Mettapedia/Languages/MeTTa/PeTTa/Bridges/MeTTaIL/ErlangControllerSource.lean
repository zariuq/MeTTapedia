module

public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.IntegerWordLibrarySource

public meta import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.IntegerWordLibrarySource
import all Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.IntegerWordLibrarySource
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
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
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! Actual sequential, mailbox-adapter, actor and portable-dispatch source
libraries loaded in declaration order. Loading checks namespace extension;
actor operations and native-rho services need their own execution proofs.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.ErlangControllerSource

open Eval BridgeKit
open scoped ProgramQuotation

def source : ProgramQuotation.QuotedProgram := petta_source_file%
  "../../../../../../../../metta/gslt/lib/gslt_erlang.metta"
  sha256 "6975ab1774bb205f3fbbb724a82ff4c539269a2c40eb4fecea45ddec5ee61088"

def rhoSource : ProgramQuotation.QuotedProgram := petta_source_file%
  "../../../../../../../../metta/gslt/lib/gslt_erlang_rho.metta"
  sha256 "623d5fcbd404d8ad592e354c1f1453340373e6b73e627de0d10ae58b9ff5389e"

def actorSource : ProgramQuotation.QuotedProgram := petta_source_file%
  "../../../../../../../../metta/gslt/lib/gslt_erlang_actors.metta"
  sha256 "259e3a8c0f7d0f4fa25b076573496c68b00fbc4f939fd6bb500f2cf6ec8090e3"

def portableSource : ProgramQuotation.QuotedProgram := petta_source_file%
  "../../../../../../../../metta/gslt/lib/gslt_erlang_actors_portable.metta"
  sha256 "5798d4ec80b40f207a6a22447e279152e260a4ceb6585b7142944ef0977a79fa"

@[expose] def library : Library := ⟨IntegerWordLibrarySource.runtime, source.program, ["gslt:er:"]⟩
@[expose] def rhoLibrary : Library := ⟨library.runtime, rhoSource.program, ["gslt:er-rho:"]⟩
@[expose] def actorLibrary : Library := ⟨rhoLibrary.runtime, actorSource.program, ["gslt:er-actor:"]⟩
def portableLibrary : Library := ⟨actorLibrary.runtime, portableSource.program,
  ["gslt:er-actor:choices-portable", "gslt:er-actor:continue-portable"]⟩
@[expose] def runtime := actorLibrary.runtime
def portableRuntime := portableLibrary.runtime

theorem checked : library.check = true := by decide +kernel
theorem rho_checked : rhoLibrary.check = true := by decide +kernel
theorem actor_checked : actorLibrary.check = true := by decide +kernel
theorem portable_checked : portableLibrary.check = true := by decide +kernel

#print axioms checked
#print axioms rho_checked
#print axioms actor_checked
#print axioms portable_checked

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.ErlangControllerSource

end
