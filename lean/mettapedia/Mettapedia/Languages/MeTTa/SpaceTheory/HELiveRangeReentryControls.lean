module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveInstalledRangeReturn
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls

/-!
# A genuine cast is a reached continuation, not a local return

The literal occurrence from the typed native word enters its actual
indexed cast. That source continuation witnesses the other case of
the return split.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReentryControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open HELiveRawBodies
open Spec.Eval.Entry (Value)
open HERawRangeContinuation (reached_readback_exact)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (limits)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (env reads call entered entry reached once reports cursor range demand resumed layout armed subject subject_checks lastOffered completed_literal)

theorem the_issued_symbolic_cast_has_a_reached_evaluation_continuation :
    ReenteredRange env .ready (reads limits.sourceDepth) 0 entered.site demand cursor range.saved entry.address
      (.symbol subject) [] reached once (reports reached) ∧
    ¬ (armed reached).1.withoutQuery .ready env.maxStackDepth := by
  have ran := (EmittedReply.symbol_job_iff (item := lastOffered.1) (subject := subject) (by cbv)).mp completed_literal
  obtain ⟨schedule,projected,kept,next,ready,exited,resume,pending⟩ :=
    (completed_range_arrival_iff (cursor := cursor) (saved := range.saved) (address := entry.address) rfl rfl).mp ran
  have inner : RawBindingScopeExit.Exits [] range.saved.scope.contains schedule (.symbol subject) projected kept := exited
  obtain ⟨rfl,rfl⟩ := ((RawBindingScopeExit.exits_retaining_all_iff (fun _ absent => by cases absent)).mp inner).2
  have checked : resumeRange env entered.site demand range.saved entry.address (.symbol subject) [] reached =
      some (.rangeCheck entered.site demand (armed reached).1 [],(armed reached).2) :=
    resume_range_exact.mpr ⟨resumed,layout,reached_readback_exact.mpr ⟨range.saved.scope,rfl,by cbv,rfl⟩,
      rfl,prepare_checked_range subject_checks.1⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (resume.symm.trans checked))
  refine ⟨⟨schedule,.symbol subject,[],(armed reached).1,(armed reached).2,exited,checked,subject_checks.2.2,
    .inl subject_checks.2.1,(completed_range_after_guard (pending_range_unbounded ..)).mp pending⟩,?_⟩
  rintro (overflow | ⟨_,delivers⟩)
  · cases overflow.symm.trans subject_checks.2.2
  · cases delivers.symm.trans subject_checks.2.1

#print axioms the_issued_symbolic_cast_has_a_reached_evaluation_continuation

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReentryControls
