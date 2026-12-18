module

public import Mettapedia.GSLT.Dynamics.ServiceFrontier
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.SharedJudgmentServiceProgramOSLF

/-!
# Resuming open service programs of the declaration-based candidate

Compare an actual frontier of the request-indexed interpretation with a
fresh completion of the small-step GSLT. The program and its native effects
are held fixed. The services answering different pieces of the frontier
need not agree, or even have a common implementation. Only a completion
under the qualified definition transports a typing judgment.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ResumingServices

open PrimeCandidates PrimeCandidates.DeclarationBased
open Presentation SharedJudgmentFragment SharedJudgmentServices SharedJudgmentServicePrograms
open SharedJudgmentServiceProgramBackend SharedJudgmentServiceProgramOSLF
open Mettapedia.GSLT.Dynamics.ServiceResumption
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers (BranchTrace)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

variable {n m k : Nat} {language : Assembly} {env : Sub Tower.Head n m}
  {code : Code n} {state : Bool} {branch : BranchTrace}
  {xs : List (Frontier.Pending (Request m) (@Response m) Bool (Outcome m) Nat)}

theorem completion_iff
    (path : Frontier.Reached state branch (Code.interpret language env code) xs) :
    Reaches language (start env code state branch)
        (.completed (Frontier.finish (invoke language) xs)) ↔
      Frontier.Agrees (invoke language) xs :=
  (completion_run_iff ..).trans (Frontier.finish_reached_iff _ _ _ path)

/-- The generated logic observes the completed list, not just some
successful branch of it. No execution qualification is needed here. -/
theorem observation_iff
    (path : Frontier.Reached state branch (Code.interpret language env code) xs) :
    (gsltOSLF (runView language m)).satisfies (S := ())
        (start env code state branch) (exactTargetNativeType (runView language m)
          (.completed (Frontier.finish (invoke language) xs))).pred ↔
      Frontier.Agrees (invoke language) xs :=
  (satisfies_exactTargetNativeType_iff_step (runView language m) _ _).trans
    ((runView_completed_iff language _ _).trans (completion_iff path))

theorem well_typed (qualified : specification.Satisfies language)
    {context : Tower.Ctx n} {target : Tower.Ctx m} {type : Tower.Tm n}
    (admitted : Admission language context code type)
    (formed : FormationSensitive.ContextFormation language.rules target)
    (typed : FormationSensitive.CtxMor language.rules context target env)
    (path : Frontier.Reached state branch (Code.interpret language env code) xs)
    (valid : Frontier.Agrees (invoke language) xs)
    {out : Output m} {v : Tower.Tm m}
    (seen : out ∈ Frontier.finish (invoke language) xs)
    (isValue : out.world.answer = .value v) :
    FormationSensitive.Judgment language.rules target v (subst env type) :=
  completion_value_admitted qualified admitted formed typed
    ((completion_iff path).mpr valid) seen isValue

/-- Substitution transports the whole set of schedulable cuts, without
assuming that native handlers at two scopes are the same. -/
theorem substituted_iff (later : Sub Tower.Head n m) (earlier : Sub Tower.Head k n)
    (p : Code k) (candidate : Assembly) :
    Frontier.Reached state branch
        (Code.interpret candidate later (p.substitute earlier)) xs ↔
      Frontier.Reached state branch (Code.interpret candidate (subComp later earlier) p) xs := by
  rw [Code.interpret_substitute]

section Example

open SharedJudgmentServicePrograms.Examples SharedJudgmentServicePrograms.AdmissionExamples

/-- Hold fixed the matched-index computation, the HOL proof request and
the two dependent binders. Before the cut use the refusing HOL service,
not a new proof source. This test double does not satisfy the HOL contract. -/
def paused (s : Bool) (b : BranchTrace) (n : ℕ) :=
  Frontier.checkpoint (invoke decliningHOL) s b (Code.interpret common ids matchingThenHOLIdentity) n

theorem before (s : Bool) (b : BranchTrace) :
    Frontier.Agrees (invoke common) (paused s b 1) := by
  intro x hx r hr
  simp only [paused, Frontier.checkpoint, matchingThenHOLIdentity, Code.interpret, requestProgram,
    matchingRequest_substitute, Resumption.request_bind, Frontier.slice, runWorldsAt_request,
    runWorldsAt_pure, List.map_cons, List.map_nil, List.mem_singleton] at hx
  subst x
  obtain rfl := List.mem_singleton.mp hr
  rfl

theorem resumed (s : Bool) (b : BranchTrace) :
    Frontier.finish (invoke common) (paused s b 1) =
      [SharedJudgmentServiceProgramBackend.Controls.nestedOutput s b] := by
  apply (SharedJudgmentServiceProgramBackend.Controls.nested_completion_iff s b _).mp
  exact (completion_iff (Frontier.checkpoint_reached _ _ _ _ _)).mpr (before s b)

theorem second_recorded (s : Bool) (b : BranchTrace) :
    (paused s b 2).map Result.replies =
      [[⟨matchingRequest 2, invoke common (matchingRequest 2)⟩,
        ⟨holRequest 2, .declined (holRequest 2)⟩]] := by
  have matchOk : (invoke decliningHOL (matchingRequest 2)).nativePayload? =
      some (matchingValue 2, matchingType 2) := matching_returned 2
  have eq := holRequest_substitute (consSub (matchingValue 2) (ids (Head := Tower.Head)))
  have paired := congrArg (fun r : Request 2 =>
    (⟨r, invoke decliningHOL r⟩ : Sigma (@Response 2))) eq
  simp only [paused, Frontier.checkpoint, matchingThenHOLIdentity, Code.interpret, requestProgram,
    matchingRequest_substitute, Resumption.request_bind, Frontier.slice, runWorldsAt_request,
    runWorldsAt_pure, List.map_cons, List.map_nil, Resumption.pure_bind, matchOk, Resumption.map,
    Result.prepend, List.cons_append, List.nil_append]
  rw [paired]
  rfl

theorem after (s : Bool) (b : BranchTrace) :
    ¬ Frontier.Agrees (invoke common) (paused s b 2) := by
  intro valid
  have seen : ∃ x ∈ paused s b 2,
      (⟨holRequest 2, .declined (holRequest 2)⟩ : Sigma (@Response 2)) ∈ x.replies := by
    have mem : [⟨matchingRequest 2, invoke common (matchingRequest 2)⟩,
        ⟨holRequest 2, .declined (holRequest 2)⟩] ∈ (paused s b 2).map Result.replies := by
      rw [second_recorded]
      exact List.mem_singleton_self _
    obtain ⟨x,hx,he⟩ := List.mem_map.mp mem
    exact ⟨x,hx,by rw [he]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
  obtain ⟨x,hx,he⟩ := seen
  have equal : invoke common (holRequest 2) = .declined (holRequest 2) := valid x hx _ he
  have yes := hol_returned 2
  rw [equal] at yes
  cases yes

/-- Exactly zero or one operations may be retained as a fresh run of
the working services. Once HOL has declined, no later cut can repair the
history, even though no native value was delivered for that request. -/
theorem installation_cutoff (s : Bool) (b : BranchTrace) (n : ℕ) :
    Reaches common (start ids matchingThenHOLIdentity s b)
      (.completed (Frontier.finish (invoke common) (paused s b n))) ↔ n ≤ 1 := by
  let program := Code.interpret common ids matchingThenHOLIdentity
  have monotone {i j : ℕ} (le : i ≤ j)
      (valid : Frontier.Agrees (invoke common) (paused s b j)) :
      Frontier.Agrees (invoke common) (paused s b i) := by
    have exactAt := Frontier.finish_iff (invoke decliningHOL) (invoke common) s b program
    exact (exactAt i).mp (Frontier.earlier _ _ _ _ program le ((exactAt j).mpr valid))
  refine (completion_iff (Frontier.checkpoint_reached (invoke decliningHOL) s b program n)).trans ?_
  constructor
  · intro valid
    exact Nat.le_of_not_gt fun lt => after s b (monotone lt valid)
  · intro le
    exact monotone le (before s b)

/-- A typed value is retained at the last admissible cut. This uses the
candidate's source typing of the actual open dependent program. -/
theorem resumed_value (s : Bool) (b : BranchTrace) :
    ∃ out ∈ Frontier.finish (invoke common) (paused s b 1),
      out.world.answer = .value nestedValue ∧
        FormationSensitive.Judgment common.rules ScopedComputation.NativeExamples.context
          nestedValue nestedType := by
  have ctx : FormationSensitive.CtxMor common.rules ScopedComputation.NativeExamples.context
      ScopedComputation.NativeExamples.context ids := by
    intro i
    simpa only [ids, subst_ids] using (FormationSensitive.Typing.var
      (R := common.rules) (Γ := ScopedComputation.NativeExamples.context) i)
  have seen : SharedJudgmentServiceProgramBackend.Controls.nestedOutput s b ∈
      Frontier.finish (invoke common) (paused s b 1) := by
    rw [resumed]
    exact List.mem_singleton_self _
  refine ⟨_,seen,rfl,?_⟩
  have typed := well_typed common_qualified nested_admitted nested_admitted.context_formed ctx
    (Frontier.checkpoint_reached _ _ _ _ _) (before s b) seen (v := nestedValue) rfl
  simpa only [subst_ids] using typed

end Example

end Mettapedia.Languages.MeTTa.PrimeComparisons.ResumingServices
