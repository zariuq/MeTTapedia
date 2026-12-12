module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIRExecutable
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CompleteEmission

/-! The plan and metadata used to prepare a Datalog closure invocation. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIR.ClosureMachine

open Mettapedia.Languages.Datalog
open Mettapedia.GSLT.LanguageDef CettaWire
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL

def metadataTerm (prepared : Executable.Prepared) : Term := encodeList (fun (ordinal,clause) =>
  .application "SnapshotClause" [.natural ordinal,
    encodeList (fun name => .application "SnapshotVariable" [.string name,.string (Join.logicalVariable name)])
      (DerivationIdentity.clauseVariables clause),.natural clause.positiveAtoms.length])
    (LPBridge.numberedClauses prepared.source)

def spec (prepared : Executable.Prepared) (facts : List Pattern) : CompleteEmission.Spec :=
  ⟨Executable.plan prepared facts,[],.base "DlStatement",.standard⟩

def standardTerm (prepared : Executable.Prepared) : Term :=
  StandardWire.commitTerm (Executable.plan prepared []) .standard (CompleteEmission.table (spec prepared []))

end Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIR.ClosureMachine
