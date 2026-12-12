module

public import Mettapedia.Languages.MeTTa.PeTTa.ProgramQuotation

/-! The snapshot closure program shared by emission and the execution proof. -/


@[expose] public section

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.SnapshotClosureExecution

open scoped ProgramQuotation

def source : ProgramQuotation.QuotedProgram := petta_source_file%
  "../../../../../../../../metta/gslt/lib/gslt_snapshot_closure.metta"
  sha256 "218414e7a7db53f0237aad266f2bda83e802bbd1b4b94365f4a73a7a6e69102d"

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.SnapshotClosureExecution
