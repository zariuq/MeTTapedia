module

import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.GSLT.Compilation.ModeCoverage
import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel
import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Finite
import Mettapedia.GSLT.Compilation.Hosting.Premises.FreshCallClosure
import Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay
import Mettapedia.GSLT.Compilation.Hosting.Premises.CallScheduleRefinement
import Mettapedia.GSLT.Compilation.Hosting.Premises.Scope
import Mettapedia.GSLT.Compilation.PrivateCalls.Comparison.LazyComparison
import Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootInevitability
import Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootProducers
import Mettapedia.GSLT.Compilation.PrivateCalls.Execution.EachPremise
import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.ReceiptBudget
import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Resumption
import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.HandleRenaming
import Mettapedia.Machines.Storage.Regions
import Mettapedia.Machines.Storage.Interning
import Mettapedia.Machines.VersionedValidation.ReadAuthority
import Mettapedia.Machines.VersionedValidation.ReadReceipts
import Mettapedia.Machines.VersionedValidation.Publication
import Mettapedia.Machines.VersionedValidation.SupportClosure

/-! # Axiom audit for scoped evaluation

Check the source semantics, compilation into scoped Transform rules,
and tabled evaluation.
-/

#audit_standard_axioms [Mettapedia.GSLT.Compilation.PrivateCalls.Source,
  Mettapedia.GSLT.Compilation.PrivateCalls.Compile,
  Mettapedia.GSLT.Compilation.PrivateCalls.Comparison,
  Mettapedia.GSLT.Compilation.ModeCoverage,
  Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn,
  Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel,
  Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Finite,
  Mettapedia.GSLT.Compilation.Hosting.Premises.FreshCallClosure,
  Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay,
  Mettapedia.GSLT.Compilation.Hosting.Premises.CallScheduleRefinement]

#audit_standard_axioms [Mettapedia.GSLT.Compilation.Hosting.Premises.Scope,
  Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.OrderedReplies,
  Mettapedia.GSLT.Compilation.PrivateCalls.Schedule,
  Mettapedia.GSLT.Compilation.PrivateCalls.Execution.EachPremise]

#audit_standard_axioms [Mettapedia.Machines.Storage.Regions,
  Mettapedia.Machines.Storage.Interning,
  Mettapedia.Machines.VersionedValidation.ReadAuthority,
  Mettapedia.Machines.VersionedValidation.ReadReceipts,
  Mettapedia.Machines.VersionedValidation.Publication,
  Mettapedia.Machines.VersionedValidation.SupportClosure]
