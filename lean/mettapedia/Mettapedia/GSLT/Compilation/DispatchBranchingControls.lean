module

public import Mettapedia.GSLT.Compilation.DispatchBranchingRefinement
public meta import Mettapedia.GSLT.Compilation.DispatchBranchingRefinement
public import Mettapedia.GSLT.Compilation.DispatchRunControls
public meta import Mettapedia.GSLT.Compilation.DispatchRunControls
public import Mettapedia.GSLT.Compilation.ServiceReplyCoverage
public meta import Mettapedia.GSLT.Compilation.ServiceReplyCoverage
public import Mettapedia.GSLT.Compilation.DispatchStoreDomain
public meta import Mettapedia.GSLT.Compilation.DispatchStoreDomain

/-! # Competing service rules and repeated publications -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchBranchingRefinement.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open GuardedResolution.DispatchMachine (Mode)
open AuthoredDispatchMachine (Interface modeName)
open DispatchSourceResolution (Result)
open DispatchRunRefinement (Budget)

def term (name : String) : Pattern := .apply name []
private def trials (entry names : String) (mode : Mode) (f : Interface := {}) (limits : Budget := ⟨1,4,32⟩) :=
  let input := {DispatchRunRefinement.Controls.EffectfulDispatch.module with entry := some ([entry],[])}
  let strategy := "(dispatch (arms " ++ names ++ ") (effects " ++ modeName mode ++ "))"
  (DerivedEvaluator.compile [] input strategy [] f).toOption.bind fun out =>
    check out RelationEnv.empty limits (term "Clean")

private def both := "\"Draft\" \"Offer\""
def committed (arm answer world : String) : Result := (.commit arm (term answer),term world)
def first := committed "Offer" "ReadWritten" "Written"
private def second := committed "Offer" "ReadClean" "Written"

#guard trials "Trials" both .immediate = some [first]
#guard trials "Branching" both .immediate = some [first,second]
#guard trials "ForkTrial" both .speculative = some [second,committed "Draft" "ReadWritten" "Clean"]
#guard trials "ForkTrial" both .immediate = some [first]
#guard trials "Duplicate" "\"Offer\"" .speculative = some [second,second]
#guard trials "GuardReplies" both .immediate {guardOp := "ReadGuard"} = some [(.pending "Draft",term "Clean")]
#guard trials "Trials" "" .preview = some [(.exhausted,term "Clean")]
#guard trials "Branching" both .immediate {} ⟨1,4,1⟩ = none
#guard trials "Cycling" both .immediate = none

section Cycling
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open scoped LanguageDef.ModuleSource.ComputedViews
open DeterministicSegments (successors successors_exact firstReply)
open DispatchSourceResolution (Source Resolves MustResolve)

def cyclingInput : LanguageDef.ModuleSource.Module :=
  {DispatchRunRefinement.Controls.EffectfulDispatch.module with entry := some (["Cycling"],[])}
def cyclingLanguage : LanguageDef.Source :=
  module_language_view% (LanguageDef.ModuleSource.elaborate [] cyclingInput).toOption
def src : Source := ⟨cyclingLanguage,RelationEnv.empty,{},.immediate⟩
def initial := term "Clean"
def asking := src.guardTerm "Draft" initial

#guard DispatchStoreDomain.worlds cyclingLanguage "Store" = some [term "Clean",term "Written"]
#guard DispatchStoreDomain.worlds cyclingLanguage "Trial" = none

private def qualifies (entry : String) (mode : Mode) : Bool :=
  let input := {DispatchRunRefinement.Controls.EffectfulDispatch.module with entry := some ([entry],[])}
  let declaration := "(dispatch (arms " ++ both ++ ") (effects " ++ modeName mode ++ "))"
  match DerivedEvaluator.compile [] input declaration [] with
  | .ok out => DispatchStoreDomain.qualifies out RelationEnv.empty ⟨1,4,32⟩
  | .error _ => false

#guard qualifies "Trials" .immediate
#guard qualifies "Trials" .speculative
#guard qualifies "Trials" .preview
#guard qualifies "Branching" .immediate
#guard !qualifies "Cycling" .immediate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem cycling_source : (LanguageDef.ModuleSource.elaborate [] cyclingInput).toOption = some cyclingLanguage := by
  decide +kernel

private theorem guard_table : successors src.env src.language 1 asking = some [term "Proceed",asking] := by
  decide_cbv

/-- Every finite budget leaves the exhaustive guard query open, even though
    the same authored invocation has a successful publication. -/
theorem cycling_exhaustive_open (depth fuel : Nat) :
    FiniteServiceReplies.collect (successors src.env src.language depth) src.guardReply (fun _ => true) fuel asking = none :=
  FiniteServiceReplies.avoiding_loop (step := Step src.env src.language) (fun _ _ h => successors_exact h)
    src.guardReply (fun _ => true) asking rfl ((successors_exact guard_table asking).mpr (by simp)) fuel

/-- Draft can finish its guard, then fail with a write. Offer sees the write.
    A second enabled guard rule can instead be chosen on every turn. -/
theorem cycling_may_and_fails_must :
    Resolves src ["Draft","Offer"] initial first ∧
    ∀ accept, ¬ MustResolve src ["Draft","Offer"] initial accept := by
  constructor
  · refine ⟨.yes,⟨term "Proceed",.single ⟨rfl,(successors_exact guard_table _).mpr (by simp)⟩,rfl⟩,?_⟩
    have trial_ok : src.trial 1 4 "Draft" initial = some (none,term "Written") := by decide_cbv
    have trial := DeterministicSegments.answer_exact (fun _ _ h => successors_exact h)
      src.trialReply trial_ok (none,term "Written")
    refine ⟨(none,term "Written"),trial.mpr rfl,?_⟩
    have tail_ok : ((DispatchSourceResolution.plan src 1 4 ["Offer"] 1 (term "Written")).map (·.result)) = some first := by decide_cbv
    obtain ⟨p,h,eq⟩ := Option.map_eq_some_iff.mp tail_ok
    exact ((DispatchSourceResolution.plan_exact _ _ _ _ _ _ _ h).2 first).mpr eq.symm
  · intro accept must
    apply ((InevitableObservation.maximal_runs_iff asking).mp must).1
    refine ⟨fun _ => asking,rfl,fun _ => ⟨?_,rfl,(successors_exact guard_table asking).mpr (by simp)⟩⟩
    rintro ⟨v,h,_⟩
    change (none : Option PrefixVerdicts.Verdict) = some v at h
    cases h
end Cycling

end Mettapedia.GSLT.Compilation.DispatchBranchingRefinement.Controls
