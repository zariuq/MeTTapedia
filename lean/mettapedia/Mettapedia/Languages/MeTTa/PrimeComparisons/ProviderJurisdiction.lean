module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderMemory

/-!
# Local authority and the single-snapshot test

Two calls made by the same selected provider need not be checked in the
same scope. The service below uses the actual MIL checker. A request
records the authority and revision it expects. For fixed requests we
compute exactly the service information needed by the running program.

Acceptance by each authority at its own call is weaker than a common
authority validating the whole report. Neither invalidates the historical
fact that each call succeeded.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderJurisdiction

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation NeedReference
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open ProviderStrategies ProviderMemory

variable (s t u : Scope) (a b : Candidate)

def checkAt (s : Scope) : Service := ProviderDeclaration.checkService MILCheckedChain.learned.target s

theorem primitive_at :
    primitive (n := 0) MILCheckedChain.learned.target s =
      fun op x => .value (checkAt s op x) :=
  ProviderDeclaration.service_spec _ _

def receipt (s : Scope) (c : Candidate) : Term :=
  NativeWireData.encode (checkedReply MILCheckedChain.learned.target s c)

theorem at_request :
    checkAt s .check (candidateTerm a) = receipt s a :=
  ProviderDeclaration.service_reply ..

theorem reads_first : ask (checkAt s) (candidateTerm a) = receipt s a := by
  unfold ask
  simp only [candidateTerm, NativeWireData.subst_encode]
  exact at_request ..

theorem reads_second (x : Term) :
    second (checkAt s) (candidateTerm a) x = receipt s a := by
  unfold second
  simp only [candidateTerm, NativeWireData.subst_encode]
  exact at_request ..

def history (s t : Scope) (a b : Candidate) :=
  (continueWith (checkAt s) (checkAt t) (candidateTerm a) (candidateTerm b)).map probe

theorem exact_history :
    history s t a b = publish (.pair (receipt s a) (receipt t b)) := by
  rw [history, continueWith, cut, live_exact]
  change publish (.pair (ask (checkAt s) (candidateTerm a))
    (second (checkAt t) (candidateTerm b) _)) = _
  rw [reads_second, reads_first]

/-- Exactly one scope distinction survives for a fixed request.
All mismatching scopes return the same scope-mismatch receipt. -/
theorem receipt_eq_iff :
    receipt s a = receipt t a ↔ (a.request.scope = s ↔ a.request.scope = t) := by
  let d := MILCheckedChain.learned.target
  have mismatch (v : Scope) :
      RawInferenceService.check d v a = .scopeMismatch ↔ a.request.scope ≠ v := by
    unfold RawInferenceService.check
    split
    · split <;> simp_all
    · simp_all
  constructor
  · intro eq
    have same := congrArg RawInferenceService.decodeReply (NativeWireData.encode_injective eq)
    simp only [checkedReply, RawInferenceService.decode_encode_reply, Option.some.injEq] at same
    have checks : RawInferenceService.check d s a = RawInferenceService.check d t a :=
      congrArg RawInferenceService.Reply.verdict same
    apply not_iff_not.mp
    change a.request.scope ≠ s ↔ a.request.scope ≠ t
    rw [← mismatch s, ← mismatch t, checks]
  · intro agree
    by_cases h : a.request.scope = s
    · rw [← h, ← agree.mp h]
    · have h' := mt agree.mpr h
      simp only [receipt, checkedReply, RawInferenceService.evaluate, RawInferenceService.check,
        ite_eq_right h, ite_eq_right h']

theorem cut_iff :
    cut (checkAt s) (candidateTerm a) (candidateTerm b) =
      cut (checkAt t) (candidateTerm a) (candidateTerm b) ↔
      (a.request.scope = s ↔ a.request.scope = t) := by
  rw [cut_eq_iff, reads_first, reads_first, receipt_eq_iff]

theorem snapshot_iff :
    history s t a b = history u u a b ↔
      (a.request.scope = s ↔ a.request.scope = u) ∧
      (b.request.scope = t ↔ b.request.scope = u) := by
  rw [exact_history, exact_history, publish_injective.eq_iff, Tm.pair.injEq,
    receipt_eq_iff, receipt_eq_iff]

/-- A live history has a single-scope explanation exactly when the two
positive matches agree on the scope, and repeated tests of the same
scope agree on the bit. Negative replies need no common issuer. -/
theorem one_snapshot_iff :
    (∃ u, history s t a b = history u u a b) ↔
      (a.request.scope = s → b.request.scope = t → a.request.scope = b.request.scope) ∧
      (a.request.scope = b.request.scope → (a.request.scope = s ↔ b.request.scope = t)) := by
  simp only [snapshot_iff]
  constructor
  · rintro ⟨v, l, r⟩
    exact ⟨fun x y => (l.mp x).trans (r.mp y).symm,
      fun eq => l.trans (by rw [eq]; exact r.symm)⟩
  · rintro ⟨positive, consistent⟩
    by_cases x : a.request.scope = s
    · refine ⟨a.request.scope, iff_of_true x rfl, ?_⟩
      exact ⟨fun y => (positive x y).symm, fun eq => (consistent eq.symm).mp x⟩
    by_cases y : b.request.scope = t
    · refine ⟨b.request.scope, ?_, iff_of_true y rfl⟩
      exact iff_of_false x (fun eq => x ((consistent eq).mpr y))
    let v : Scope :=
      ⟨0, a.request.scope.revision + b.request.scope.revision + 1⟩
    refine ⟨v, iff_of_false x ?_, iff_of_false y ?_⟩
    all_goals
      intro impossible
      have h := congrArg RawInferenceService.Scope.revision impossible
      simp only [v] at h
      omega

/-- Changed state can invalidate the answer without invalidating the
paused computation. The second request has not been made yet. -/
theorem cut_not_answer (diff : a.request.scope ≠ b.request.scope)
    (miss : a.request.scope ≠ s) (later : b.request.scope ≠ s) :
    cut (checkAt s) (candidateTerm a) (candidateTerm b) =
      cut (checkAt b.request.scope) (candidateTerm a) (candidateTerm b) ∧
    history s s a b ≠ history b.request.scope b.request.scope a b := by
  rw [cut_iff, Ne, snapshot_iff]
  exact ⟨iff_of_false miss diff, fun h => later (h.2.mpr rfl)⟩

def exampleAt (s : Scope) : Candidate :=
  RawInferenceMILWorkload.candidate s MILCheckedChain.alice MILCheckedChain.bob
    MILCheckedChain.motherProof

def admitted (s : Scope) : Term :=
  NativeWireData.encode (RawInferenceService.encodeReply ⟨exampleAt s, .checked true⟩)

theorem local_accepts :
    receipt s (exampleAt s) = admitted s := by
  have checked := (RawInferenceService.validate_evaluated _ _ _).mp
    (RawInferenceMILWorkload.mother_service_accepted s)
  change RawInferenceService.check MILCheckedChain.learned.target s (exampleAt s) =
    .checked true at checked
  unfold receipt checkedReply RawInferenceService.evaluate
  rw [checked]
  rfl

theorem separate_success (diff : s ≠ t) :
    history s t (exampleAt s) (exampleAt t) =
      publish (.pair (admitted s) (admitted t)) ∧
    ¬ ∃ u, history s t (exampleAt s) (exampleAt t) = history u u (exampleAt s) (exampleAt t) := by
  refine ⟨by rw [exact_history, local_accepts, local_accepts], ?_⟩
  rw [one_snapshot_iff]
  exact fun h => diff (h.1 rfl rfl)

/-- A checker expecting an inference candidate is not an arbitrary
syntactic test. A reply is not a candidate, irrespective of its article. -/
theorem reply_as_candidate :
    second (checkAt u) (.var 0) (receipt s a) =
      NativeWireData.encode (RawInferenceService.encodeVerdict .malformed) := by
  change checkAt u .check (receipt s a) = _
  simp only [checkAt, ProviderDeclaration.checkService, primitive, receipt,
    NativeWireData.decode_encode, Option.bind_some]
  rfl

theorem checker_forgets :
    finalOnly (checkAt s) (checkAt u) (candidateTerm a) (.var 0) =
      finalOnly (checkAt t) (checkAt u) (candidateTerm a) (.var 0) := by
  rw [finalOnly_iff, reads_first, reads_first, reply_as_candidate, reply_as_candidate]

/-- The same pair can be distinguished if another service may inspect
the live request. Hiding the first result does not hide its use. -/
theorem another_service_separates (diff : s ≠ t) :
    ¬ ∀ later, finalOnly (checkAt s) later (candidateTerm (exampleAt s)) (.var 0) =
      finalOnly (checkAt t) later (candidateTerm (exampleAt s)) (.var 0) := by
  rw [future_iff, reads_first, reads_first, receipt_eq_iff]
  exact fun h => diff ((h (Set.mem_singleton 0)).mp rfl)

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderJurisdiction
