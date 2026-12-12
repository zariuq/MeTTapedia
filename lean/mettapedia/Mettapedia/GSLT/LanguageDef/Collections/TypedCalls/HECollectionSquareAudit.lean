module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECollectionSquareControls

/-! The typed range/square child, its actual capture, and the common-world
fold service instance. The outer collapse wrapper remains separate. -/

@[expose] public section

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls

#print axioms HECollectionSquareFrame.complete_frame

#print axioms HECollectionSquareCalls.symbol_expression_miss
#print axioms HECollectionSquareCalls.symbol_frontier
#print axioms HECollectionSquareCalls.number_call
#print axioms HECollectionSquareCalls.empty_call

#print axioms HECollectionSquareBatches.argument_branches
#print axioms HECollectionSquareBatches.calls

#print axioms HECollectionSquareRange.call_closed
#print axioms HECollectionSquareRange.call_read
#print axioms HECollectionSquareRange.argument_admission
#print axioms HECollectionSquareRange.selection
#print axioms HECollectionSquareRange.source
#print axioms HECollectionSquareRange.retained_run

#print axioms HECollectionSquareCapture.surviving_values
#print axioms HECollectionSquareCapture.source

#print axioms HECollectionFoldWorldServices.append_policy
#print axioms HECollectionFoldWorldServices.emitter
#print axioms HECollectionFoldWorldServices.append_interface
#print axioms HECollectionFoldWorldServices.source

#print axioms HECollectionSquareControls.cross_zero_duplicates
#print axioms HECollectionSquareControls.empty_range_returns_terminal_empty
#print axioms HECollectionSquareControls.capture_keeps_both_ones
#print axioms HECollectionSquareControls.raw_range_type_is_not_its_numeric_results

