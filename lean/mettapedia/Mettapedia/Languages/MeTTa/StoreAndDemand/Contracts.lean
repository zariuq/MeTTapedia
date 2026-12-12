module

public import Mettapedia.Languages.MeTTa.StoreAndDemand.StoreEffects
public import Mettapedia.Languages.MeTTa.StoreAndDemand.PeTTaSelection
public import Mettapedia.Languages.MeTTa.StoreAndDemand.ValidationReuse
public import Mettapedia.Languages.MeTTa.StoreAndDemand.RunReceipts
public import Mettapedia.Languages.MeTTa.StoreAndDemand.Demand
public import Mettapedia.Languages.MeTTa.StoreAndDemand.SearchCursor

/-!
# Store and demand acceptance contracts

This entry imports the source-level contracts, their occurrence-step adapters,
the scoped selector theorem, and first-answer/ownership observations. The
executable calibration fixtures are in `MettaKernel/Examples/StoreAndDemand`.
Neither the import closure nor the fixture replay proves CeTTa's C implementation.
-/
