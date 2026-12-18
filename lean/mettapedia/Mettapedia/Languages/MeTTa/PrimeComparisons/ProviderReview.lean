module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderJurisdiction

/-!
# Replaying the first proof in a pair of provider calls

The policy is chosen in the program, and the second request is open in
the first reply. The client supplies a native path from that first reply to
the one submitted for qualification. The path is returned, not treated
as admission. Qualification uses the service available at the time of
the review.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderReview

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation NeedReference Presentation.PolarizedNeed Presentation.PolarizedNeedMachine
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open Strategies ProviderStrategies ProviderJurisdiction

variable {n v k : Nat}

abbrev D : Tower.Tm n := NativeWireData.dataType

def path (x y : Fin n) : Tower.Tm n := .id D (.var x) (.var y)

def checkedType : Tower.Tm (n + 2) := .sigma D (path 2 2)

def reportType : Tower.Tm n := .sigma D (.sigma D checkedType)

def review (q : Request) : Program (n + 2) v k :=
  .nativeLambda (.nativeLambda
    (.sequenceSigma (.call .qualify (admissionArgument q (.var 1)))
      (.returnValue (.native (.var 1)))))

def reviewType : CTy Tower.Head (n + 2) :=
  .nativePi D (.nativePi (path 2 0) (.returns (.native (.sigma D (path 4 2)))))

def useReview (q : Request) : Program (n + 2) v k :=
  .nativeApply (.nativeApply (review q) (.var 1)) (.refl (.var 1))

def clientBody (q : Request) (a : Tower.Tm n) (b : Tower.Tm (n + 1)) : Program n v k :=
  .valueLambda
    (.sequenceSigma (.nativeApply (.forceThunk (.variable 0)) a)
      (.sequenceSigma (.nativeApply (.forceThunk (.variable 0)) b) (useReview q)))

def submit (q : Request) (a : Tower.Tm n) (b : Tower.Tm (n + 1)) : Program n v k :=
  usePolicy menu selectProvider (clientBody q a b)

variable (Γ : Tower.Ctx n) (Δ : Fin v → VTy Tower.Head n) (Ξ : Fin k → CTy Tower.Head n)

abbrev Has (p : Program n v k) (B : CTy Tower.Head n) :=
  ComputationTyping NativeWireData.rules signature Γ Δ Ξ p B

abbrev Ty (x A : Tower.Tm n) := FormationSensitive.Typing NativeWireData.rules Γ x A

theorem path_sort {i j : Fin n} (x : Ty Γ (.var i) D) (y : Ty Γ (.var j) D) :
    Ty Γ (path i j) (.head (.sort Tower.zero)) :=
  .idForm (NativeWireData.dataType_formed Γ) (.sort _) x y

theorem path_fibre {i j : Fin n} (x : Ty Γ (.var i) D) (y : Ty Γ (.var j) D) :
    NativeFormation NativeWireData.rules Γ (path i j) :=
  ⟨_, .sort _, path_sort Γ x y⟩

theorem sigma_data {B : Tower.Tm (n + 1)}
    (body : NativeFormation NativeWireData.rules (.snoc Γ D) B) :
    NativeFormation NativeWireData.rules Γ (.sigma D B) := by
  obtain ⟨_, h, formed⟩ := body
  cases h with
  | sort l =>
    exact ⟨.sort (.max Tower.zero l), .sort _,
      .sigmaForm (NativeWireData.dataType_formed Γ) (.sort _) formed (.sort _) (.sorts _ _)⟩

abbrev pairCtx := (Γ.snoc D).snoc D

theorem report_formed : NativeFormation NativeWireData.rules Γ reportType :=
  sigma_data Γ (sigma_data _ (sigma_data _ (path_fibre _ (.var 2) (.var 2))))

theorem review_typed (q : Request) (vs : Fin v → VTy Tower.Head (n+2))
    (ns : Fin k → CTy Tower.Head (n+2)) :
    Has (pairCtx Γ) vs ns (review q) reviewType := by
  let c := (pairCtx Γ).snoc D
  have eq : NativeFormation NativeWireData.rules c (path 2 0) :=
    path_fibre _ (.var 2) (.var 0)
  have out : NativeFormation NativeWireData.rules (c.snoc (path 2 0))
      (.sigma D (path 4 2)) := sigma_data _ (path_fibre _ (.var 4) (.var 2))
  refine .nativeLambda (data_formed _) (.nativePi eq (.returns (.native out)))
    (.nativeLambda eq (.returns (.native out)) (.sequenceSigma out ?_ ?_))
  · exact .call (operation_formed .qualify) (admissionArgument_typed q (.var 1))
  · exact .returnValue (.native (.var 1))

theorem useReview_typed (q : Request) (vs : Fin v → VTy Tower.Head (n+2))
    (ns : Fin k → CTy Tower.Head (n+2)) :
    Has (pairCtx Γ) vs ns (useReview q) (.returns (.native checkedType)) :=
  .nativeApply (.nativeApply (review_typed Γ q vs ns) (.var 1)) (.reflIntro (.var 1))

theorem typed (q : Request) {a : Tower.Tm n} {b : Tower.Tm (n + 1)}
    (first : Ty Γ a D) (later : Ty (.snoc Γ D) b D) :
    Has Γ Δ Ξ (submit q a b) (.returns (.native reportType)) := by
  have P := provider_type_formed Γ
  have R : ComputationFormation NativeWireData.rules Γ (.returns (.native reportType)) :=
    .returns (.native (report_formed Γ))
  refine usePolicy_typed (menu_typed P R) (selectProvider_typed ..)
    (.valueLambda (.thunk P) R (.sequenceSigma (report_formed Γ) ?_ ?_))
  · exact .nativeApply (B := .returns (.native D)) (.forceThunk (.variable 0)) first
  · have tail : NativeFormation NativeWireData.rules (Γ.snoc D) (.sigma D checkedType) :=
      sigma_data _ (sigma_data _ (path_fibre _ (.var 2) (.var 2)))
    exact .sequenceSigma tail
      (.nativeApply (B := .returns (.native D)) (.forceThunk (.variable 0)) later)
      (useReview_typed Γ q _ _)

open Mettapedia.Languages.MeTTa.PrimeCandidates.SharedJudgmentFragment

theorem typed_in_extension (language : Assembly) (preserved : DeclarationsPreserved language)
    (q : Request) {a : Tower.Tm n} {b : Tower.Tm (n + 1)}
    (first : Ty Γ a D) (later : Ty (.snoc Γ D) b D) :
    ComputationTyping language.rules signature Γ Δ Ξ (submit q a b)
      (.returns (.native reportType)) :=
  ComputationTyping.transfer (Atlas.StrategyTyping.wire_requirements language preserved)
    (typed Γ Δ Ξ q first later)

def start (q : Request) (a : Tower.Tm 0) (b : Tower.Tm 1) :=
  [initial (submit q a b)]

variable (q : Request) (a : Tower.Tm 0) (b : Tower.Tm 1) (s t u : Service)

def paused (q : Request) (a : Tower.Tm 0) (b : Tower.Tm 1) (s t : Service) :=
  run t 12 (run s 33 (ProviderReview.start q a b))

def reviewed (q : Request) (a : Tower.Tm 0) (b : Tower.Tm 1) (s t u : Service) :=
  run u 15 (ProviderReview.paused q a b s t)

def packet (x y decision : Tower.Tm 0) : Tower.Tm 0 :=
  .pair x (.pair y (.pair decision (.refl x)))

def packetFor :=
  packet (ask s a) (ProviderMemory.second t b (ask s a))
    (u .qualify (admissionArgument q (ask s a)))

private def env (x y : Tower.Tm 0) : Sub Tower.Head 4 0 :=
  Fin.cases (.refl x) (Fin.cases x (Fin.cases y (Fin.cases x Fin.elim0)))

private def replayed (q : Request) (u : Service) (x y : Tower.Tm 0) :=
  packet x y (u .qualify (subst (env x y) (admissionArgument q (.var 1))))

set_option maxHeartbeats 1500000 in
theorem review_exact :
    (reviewed q a b s t u).map probe =
      ProviderMemory.publish (packetFor q a b s t u) := by
  have equality : (reviewed q a b s t u).map probe =
      ProviderMemory.publish (replayed q u (ask s a) (ProviderMemory.second t b (ask s a))) := by
    run_tac ProviderDeclaration.byConversion
  rw [equality, replayed, subst_admissionArgument]
  rfl

set_option maxHeartbeats 800000 in
theorem still_running :
    (ProviderReview.paused q a b s t).map (fun m => (isHalted m, nativeResult m, effects m)) =
      paths.map (fun h => (false, none, h)) := by
  run_tac ProviderDeclaration.byConversion

set_option maxHeartbeats 800000 in
theorem all_finished :
    (reviewed q a b s t u).all isHalted = true := by
  run_tac ProviderDeclaration.byConversion

/-- The selected policy controls only correlations of the provider
identities. At review time the actual first result and its native path
are still available regardless of which selections were shared. -/
theorem first_at_review :
    (reviewed q a b s t u).map nativeResult =
      List.replicate 6 (some (packetFor q a b s t u)) := by
  have traces := congrArg (List.map Prod.fst) (review_exact q a b s t u)
  rw [List.map_map] at traces
  exact traces

theorem frozen_exact (extra : ℕ) :
    run s (60 + extra) (ProviderReview.start q a b) = reviewed q a b s s s := by
  rw [run_add, run_add s 45 15, run_add s 33 12]
  exact NeedLocalSteps.runFrontier_halted (api s) _ _ (all_finished q a b s s s)

/-! The review service can be selected independently of the issuer. -/

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.GSLT.LanguageDef.InferenceCettaWire
open Mettapedia.GSLT.LanguageDef.InferenceLanguageWire
open Mettapedia.OSLF.MeTTaIL.Syntax

variable (issuer reviewer : ValidatedCalculusLanguageDef) (birth current : Scope) (c : Candidate)

open ProviderDeclaration (checkService service_spec service_reply)

theorem first_issued :
    ask (checkService issuer birth) (candidateTerm c) =
      NativeWireData.encode (checkedReply issuer birth c) := by
  simp only [ask, candidateTerm, NativeWireData.subst_encode]
  exact service_reply ..

def verdict (q : Request) (issuer reviewer : ValidatedCalculusLanguageDef)
    (birth current : Scope) (c : Candidate) :=
  RawInferenceService.validate reviewer current q (RawInferenceService.evaluate issuer birth c)

def decision (allow : Bool) : Tower.Tm 0 :=
  NativeWireData.encode (admissionVerdict (some allow))

theorem service_decision :
    checkService reviewer current .qualify
        (admissionArgument q (ask (checkService issuer birth) (candidateTerm c))) =
      decision (verdict q issuer reviewer birth current c) := by
  have reply := primitive_qualify (n := 0) reviewer current q (RawInferenceService.evaluate issuer birth c)
  rw [service_spec] at reply
  rw [first_issued]
  exact Produced.value.inj reply

/-- Read the admission field of the *completed* machine response.
Absence of a completed response is not a negative decision. -/
def accepted : Option (Tower.Tm 0) → Prop
  | some (.pair _ (.pair _ (.pair d _))) => d = decision true
  | _ => False

def runReview (q : Request) (b : Tower.Tm 1) (t : Service)
    (issuer reviewer : ValidatedCalculusLanguageDef) (birth current : Scope) (c : Candidate) :=
  reviewed q (candidateTerm c) b (checkService issuer birth) t (checkService reviewer current)

theorem any_result {m : State}
    (member : m ∈ runReview q b t issuer reviewer birth current c) :
    nativeResult m =
      some (packet (ask (checkService issuer birth) (candidateTerm c))
        (ProviderMemory.second t b (ask (checkService issuer birth) (candidateTerm c)))
        (decision (verdict q issuer reviewer birth current c))) := by
  have found := List.mem_map_of_mem (f := nativeResult) member
  rw [runReview, first_at_review, List.mem_replicate] at found
  rw [found.2, packetFor, service_decision]

theorem any_accepted_iff {m : State}
    (member : m ∈ runReview q b t issuer reviewer birth current c) :
    accepted (nativeResult m) ↔ verdict q issuer reviewer birth current c = true := by
  rw [any_result _ _ _ _ _ _ _ _ member]
  change decision _ = decision true ↔ _
  exact ⟨fun h => Option.some.inj (admissionVerdict_injective (NativeWireData.encode_injective h)),
    fun h => congrArg decision h⟩

/-- No branch can claim authority merely by presenting the path.
Both the issuing and reviewing checkers must accept the same article. -/
theorem authorised_iff :
    verdict q issuer reviewer birth current c = true ↔
      c.request = q ∧ RawInferenceService.check issuer birth c = .checked true ∧
        RawInferenceService.check reviewer current c = .checked true :=
  RawInferenceService.validate_iff ..

theorem scope_necessary (h : verdict q issuer reviewer birth current c = true) :
    c.request = q ∧ q.scope = birth ∧ birth = current := by
  obtain ⟨eq, first, last⟩ := (authorised_iff ..).mp h
  have x := ((RawInferenceService.check_accepted_iff ..).mp first).1
  have y := ((RawInferenceService.check_accepted_iff ..).mp last).1
  exact ⟨eq, eq ▸ x, x.symm.trans y⟩

theorem review_reconstructs {m : State}
    (member : m ∈ runReview q b t issuer reviewer birth current c)
    (ok : accepted (nativeResult m)) :
    q.scope = current ∧ ∃ goal raw, decodePattern q.goal = some goal ∧
      decodeRawProof c.article = some raw ∧
      ∃ derivation : Derivation reviewer goal, derivation.erase = raw :=
  RawInferenceService.validate_sound reviewer current q
    (RawInferenceService.evaluate issuer birth c) ((any_accepted_iff _ _ _ _ _ _ _ _ member).mp ok)

/-- The selected reviewer must supply meanings for its own rules. -/
theorem review_interprets {Meaning : Pattern → Type*}
    (sem : InferenceProofRelevantSemanticExtension.CalculusLanguageSemantics reviewer Meaning)
    {m : State} (member : m ∈ runReview q b t issuer reviewer birth current c)
    (ok : accepted (nativeResult m)) :
    ∃ goal raw, decodePattern q.goal = some goal ∧ decodeRawProof c.article = some raw ∧
      ∃ derivation : Derivation reviewer goal, derivation.erase = raw ∧ Nonempty (Meaning goal) :=
  RawInferenceService.validate_meaning reviewer sem current q
    (RawInferenceService.evaluate issuer birth c)
    ((any_accepted_iff _ _ _ _ _ _ _ _ member).mp ok)

theorem inhabited :
    ∃ m, m ∈ runReview q b t issuer reviewer birth current c := by
  apply List.exists_mem_of_ne_nil
  intro empty
  have count := congrArg List.length (first_at_review q (candidateTerm c) b
    (checkService issuer birth) t (checkService reviewer current))
  unfold runReview at empty
  rw [empty, List.map_nil] at count
  cases count

/-- No hidden payload assumption: old and new vocabulary checks are
part of the classification, independently of exact derivability. -/
theorem authorised_canonical (goal : Pattern) (raw : RawProof) :
    let submitted := RawInferenceService.canonicalCandidate birth goal raw
    (∃ m ∈ runReview submitted.request b t issuer reviewer birth current submitted,
        accepted (nativeResult m)) ↔
      birth = current ∧
      ((RuntimeInferenceLanguage.ofDefinition issuer.1).proofPayloadsValid raw = true ∧
        ∃ d : Derivation issuer goal, d.erase = raw) ∧
      ((RuntimeInferenceLanguage.ofDefinition reviewer.1).proofPayloadsValid raw = true ∧
        ∃ d : Derivation reviewer goal, d.erase = raw) := by
  intro candidate
  have check (lang : ValidatedCalculusLanguageDef) :
      RawInferenceService.check lang birth candidate = .checked true ↔
        (RuntimeInferenceLanguage.ofDefinition lang.1).proofPayloadsValid raw = true ∧
        ∃ d : Derivation lang goal, d.erase = raw := by
    rw [RawInferenceService.check_canonical, RawInferenceService.Verdict.checked.injEq,
      RuntimeInferenceLanguage.checkRaw_iff]
  constructor
  · rintro ⟨m, member, observed⟩
    have result := (any_accepted_iff _ _ _ _ _ _ _ _ member).mp observed
    obtain ⟨_, _, rfl⟩ := scope_necessary _ _ _ _ _ _ result
    obtain ⟨_, issued, now⟩ := (authorised_iff ..).mp result
    exact ⟨rfl, (check _).mp issued, (check _).mp now⟩
  · rintro ⟨rfl, issued, now⟩
    obtain ⟨m, member⟩ := inhabited candidate.request b t issuer reviewer birth birth candidate
    exact ⟨m, member, (any_accepted_iff _ _ _ _ _ _ _ _ member).mpr
      ((authorised_iff ..).mpr ⟨rfl, (check _).mpr issued, (check _).mpr now⟩)⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderReview
