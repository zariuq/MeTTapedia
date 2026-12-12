module

public import Mettapedia.OSLF.NativeTypes.Generation.IndexedModal.PolicyControls
public import Mettapedia.OSLF.NativeTypes.Generation.IndexedModal.Consumers
public meta import Mettapedia.OSLF.NativeTypes.Generation.IndexedModal.Consumers
public import Mettapedia.OSLF.NativeTypes.Generation.IndexedModal.JoinedRuntime
public meta import Mettapedia.OSLF.NativeTypes.Generation.IndexedModal.JoinedRuntime

/-! Runtime controls for joined indexed modal formation and receipts. -/


@[expose] public section

open Mettapedia.OSLF.NativeTypes.Generation
open IndexedModal

#eval JoinedRuntime.formation Consumers.sharedLanguage
