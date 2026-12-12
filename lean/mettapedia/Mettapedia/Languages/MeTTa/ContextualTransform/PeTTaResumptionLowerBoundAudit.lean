module

public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaEquationHeadElision

import all Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaEquationHeadElision
import all Batteries.Data.List.Basic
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
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

namespace Mettapedia.Languages.MeTTa.ContextualTransform

#print axioms PeTTaResumptionLowerBound.source_trace
#print axioms PeTTaResumptionLowerBound.liveAnswers_eq
#print axioms PeTTaResumptionLowerBound.rigid_head_fails_after_install
#print axioms PeTTaResumptionLowerBound.retaining_data_agrees_iff
#print axioms PeTTaResumptionLowerBound.every_world_schedule_is_realizable
#print axioms PeTTaResumptionLowerBound.notification_or_read
#print axioms PeTTaResumptionLowerBound.pull_read_lower_bound
#print axioms PeTTaResumptionLowerBound.quiet_run_still_polls
#print axioms PeTTaResumptionLowerBound.polling_attains_bound
#print axioms PeTTaResumptionLowerBound.relinking_has_zero_pull_reads
#print axioms PeTTaResumptionLowerBound.one_read_per_answer_at_any_depth
#print axioms PeTTaStaticHeadElision.afterEditor_eq
#print axioms PeTTaStaticHeadElision.installsAt_primitive_recursive
#print axioms PeTTaStaticHeadElision.safeToHoist_iff_nonhalting
#print axioms PeTTaStaticHeadElision.safeToHoist_not_re
#print axioms PeTTaStaticHeadElision.exact_elision_undecidable
#print axioms PeTTaStaticHeadElision.sound_recognizer_misses_safe_editor
#print axioms PeTTaEquationHeadElision.installs_iff_equationHalts
#print axioms PeTTaEquationHeadElision.input_term_primitive_recursive
#print axioms PeTTaEquationHeadElision.safeOnInput_iff
#print axioms PeTTaEquationHeadElision.same_safe_inputs
#print axioms PeTTaEquationHeadElision.exact_equation_elision_undecidable

end Mettapedia.Languages.MeTTa.ContextualTransform

end
