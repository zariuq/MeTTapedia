module

public import Mettapedia.Computability.PNP.CruxKpolyBridgeCurrentStatus

/-!
# PNP crux live-status bridge

Compatibility import surface for the decomposed PNP crux ledger's live current
status.  The artificial gap-completed ledger packet is deliberately not
re-exported here; import `CruxKpolyBridgeGapLedger` explicitly for regression
bookkeeping about a constructed gap-closure packet.
-/
