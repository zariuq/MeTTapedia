module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewTransport
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationExtension

/-!
# Can the original scoped implementation perform proof review?

Fix the code, term environment and observer. The Boolean state can
affect the example handler's intents, but it cannot affect its list
of returned terms. In particular no encoding of an authority change
*only* into that state can realize two different review decisions.
We then embed those primitives and a scoped checker on independent
components of a larger world.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewImplementation

open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory
open Mettapedia.Languages.MeTTa.PrimeCandidates
open DeclarationBased SharedJudgmentFragment
open Presentation ScopedComputation
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open ProviderReview

variable {n m : ℕ}

theorem native_answers : AnswersOnly (common.execution m).primitive := by
  intro op x s p t q
  cases op <;> rfl

theorem fixed_answers (σ : Sub Tower.Head n m) (program : Code Tower.Head NativeExamples.Operation n)
    (s t : Bool) (p q : BranchTrace) :
    results (common.execution m).primitive σ program s p =
      results (common.execution m).primitive σ program t q :=
  answers_congr _ native_answers σ program s p t q

/-- A fixed first request and second program, varying only the
authority consulted for the final admission. -/
def accepts (t : ProviderStrategies.Service) (s : Scope) : Prop :=
  ReviewTransport.acceptedRun (.var 0) t scope s MILCheckedChain.learned.target
    MILCheckedChain.learned.target (MILCheckedChain.relates MILCheckedChain.alice
      MILCheckedChain.carol) MILCheckedChain.grandparentProof

theorem accepts_iff (t : ProviderStrategies.Service) (s : Scope) :
    accepts t s ↔ scope = s := by
  constructor
  · intro h
    exact ((ReviewTransport.run_iff ..).mp h).1
  · rintro rfl
    exact ReviewTransport.chain_accepted ..

/-- No restriction on the encoder of scopes into state and initial
branch, or on how the client reads the ordered native answers. -/
theorem no_state_only (σ : Sub Tower.Head n m) (program : Code Tower.Head NativeExamples.Operation n)
    (encode : Scope → Bool × BranchTrace) (observe : List (Tower.Tm m) → Prop)
    (t : ProviderStrategies.Service) :
    ¬ ∀ s, observe (results (common.execution m).primitive σ program (encode s).1 (encode s).2) ↔
      accepts t s := by
  intro valid
  let other : Scope := ⟨scope.authority, scope.revision + 1⟩
  have here := (valid scope).mpr ((accepts_iff ..).mpr rfl)
  rw [fixed_answers σ program _ (encode other).1 _ (encode other).2] at here
  have wrong := (accepts_iff ..).mp ((valid other).mp here)
  exact (by decide : scope ≠ other) wrong

open Mettapedia.GSLT.LanguageDef
open ProviderDeclaration (checkService)
open ImplementationStudy (Implementation)
open Mettapedia.Algebra.FocusedAccess

abbrev World := ValidatedCalculusLanguageDef × Scope

def replay (m : ℕ) : Implementation Tower.Head Operation World Operation m where
  handler op x := .read fun w => .intent op (.pure (checkService w.1 w.2 op x))
  primitive op x w b := [⟨b, checkService w.1 w.2 op x, w, [op]⟩]

theorem replay_qualified (m : ℕ) :
    (ImplementationStudy.specification common.rules signature).Satisfies (replay m) := by
  apply (ImplementationStudy.satisfies_iff ..).mpr
  constructor
  · intro _ _ _ _
    rfl
  · intro Γ op x w b result _ _ member
    have eq := List.mem_singleton.mp member
    subst result
    apply HOLNativeRelatorCompatibility.wire_typing
    cases op <;> exact NativeWireData.encode_typing Γ _

abbrev Joined := NativeExamples.Operation ⊕ Operation

def joined (m : ℕ) : Implementation Tower.Head Joined (Bool × World) (ℕ ⊕ Operation) m where
  handler := Sum.elim
    (fun o x => ((common.execution m).handler o x).focus Slots.left Sum.inl)
    (fun o x => ((replay m).handler o x).focus Slots.right Sum.inr)
  primitive := Sum.elim
    (framed Slots.left Sum.inl (common.execution m).primitive)
    (framed Slots.right Sum.inr (replay m).primitive)

def jointSignature := NativeExamples.signature.merge signature

theorem joined_qualified (m : ℕ) :
    (ImplementationStudy.specification common.rules jointSignature).Satisfies (joined m) := by
  obtain ⟨left, p⟩ := (ImplementationStudy.satisfies_iff ..).mp (common_execution m)
  obtain ⟨right, q⟩ := (ImplementationStudy.satisfies_iff ..).mp (replay_qualified m)
  apply (ImplementationStudy.satisfies_iff ..).mpr
  constructor
  · intro op x state branch
    cases op with
    | inl o =>
      simp only [joined, Sum.elim_inl, run_focus, left o, framed]
    | inr o =>
      simp only [joined, Sum.elim_inr, run_focus, right o, framed]
  · intro Γ
    exact (primitive_merge_iff ..).mpr
      ⟨(p Γ).frame Slots.left Sum.inl, (q Γ).frame Slots.right Sum.inr⟩

theorem old_typing (Γ : Tower.Ctx n) (p : Code Tower.Head NativeExamples.Operation n)
    (A : Tower.Tm n) :
    Typing common.rules jointSignature Γ (p.relabel Sum.inl) A ↔
      Typing common.rules NativeExamples.signature Γ p A :=
  typing_relabel_iff _ (fun _ => rfl) (fun _ => rfl)

theorem old_runs (σ : Sub Tower.Head n m) (p : Code Tower.Head NativeExamples.Operation n)
    (x : Bool) (authority : World) (path : BranchTrace) :
    runWorldsAt ((p.relabel Sum.inl).interpret (joined m).handler σ) (x,authority) path =
    (runWorldsAt (p.interpret (common.execution m).handler σ) x path).map
      (WorldResult.frame Slots.left Sum.inl (x,authority)) := by
  rw [Code.interpret_focus Slots.left (Sum.inl : ℕ → ℕ ⊕ Operation) (common.execution m).handler
    (joined m).handler Sum.inl (fun _ _ => rfl), run_focus]
  rfl

theorem service_typing (Γ : Tower.Ctx n) (p : Code Tower.Head Operation n) (A : Tower.Tm n) :
    Typing common.rules jointSignature Γ (p.relabel Sum.inr) A ↔
      Typing common.rules signature Γ p A :=
  typing_relabel_iff _ (fun _ => rfl) (fun _ => rfl)

def auditType : Tower.Tm (n + 1) := .sigma D (.id D (.var 1) (.var 1))

def inspect (q : Request) : Code Tower.Head Operation (n + 1) :=
  .sequenceSigma (.call .qualify (admissionArgument q (.var 0)))
    (.returnValue (.refl (.var 1)))

abbrev input : Tower.Ctx 1 := .snoc .nil D

theorem data_typed (Γ : Tower.Ctx n) :
    FormationSensitive.Typing common.rules Γ D (.head (.sort Tower.zero)) :=
  HOLNativeRelatorCompatibility.wire_typing (NativeWireData.dataType_formed Γ)

theorem auditType_formed (Γ : Tower.Ctx n) :
    FormationSensitive.Typing common.rules (Γ.snoc D) auditType
      (.head (.sort (.max Tower.zero Tower.zero))) :=
  .sigmaForm (data_typed _) (.sort _)
    (.idForm (data_typed _) (.sort _) (.var 1) (.var 1)) (.sort _) (.sorts _ _)

theorem inspect_typed (Γ : Tower.Ctx n) (q : Request) :
    Typing common.rules signature (Γ.snoc D) (inspect q) auditType := by
  apply Typing.sequenceSigma (auditType_formed Γ) (.sort _)
  · exact .call (PolarizedNeed.OperationFormation.transfer
      (Atlas.StrategyTyping.wire_requirements common common_declarations) (operation_formed .qualify))
      (HOLNativeRelatorCompatibility.wire_typing (admissionArgument_typed q (.var 0)))
  · exact .returnValue (.reflIntro (.var 1))

def load (x : Tower.Tm m) : Sub Tower.Head 1 m := Fin.cases x Fin.elim0

def check (q : Request) (x : Tower.Tm m) (w : World) : Tower.Tm m :=
  .pair (checkService w.1 w.2 .qualify (admissionArgument q x)) (.refl x)

theorem inspect_world (q : Request) (x : Tower.Tm m) (s : Bool) (w : World) (path : BranchTrace) :
    ((inspect q).relabel Sum.inr).worlds (joined m).primitive (load x) (s,w) path =
      [⟨path, check q x w, (s,w), [.inr .qualify]⟩] := by
  simp only [inspect, Code.relabel, Code.worlds, subst_admissionArgument]
  rfl

theorem inspect_run (q : Request) (x : Tower.Tm m) (s : Bool) (w : World) (path : BranchTrace) :
    runWorldsAt (((inspect q).relabel Sum.inr).interpret (joined m).handler (load x)) (s,w) path =
      [⟨path, check q x w, (s,w), [.inr .qualify]⟩] := by
  rw [ImplementationStudy.qualified_worlds _ (joined_qualified m), inspect_world]

theorem check_typed {Γ : Tower.Ctx m} (formed : FormationSensitive.ContextFormation common.rules Γ)
    {x : Tower.Tm m} (typed : FormationSensitive.Typing common.rules Γ x D)
    (q : Request) (w : World) :
    FormationSensitive.Judgment common.rules Γ (check q x w) (.sigma D (.id D (rename wk x) (rename wk x))) := by
  have ctx : FormationSensitive.ContextFormation common.rules input :=
    .snoc .nil (HOLNativeRelatorCompatibility.wire_typing (NativeWireData.dataType_formed _)) (.sort _)
  have σ : FormationSensitive.CtxMor common.rules input Γ (load x) := by
    intro i
    exact Fin.cases typed (fun j => Fin.elim0 j) i
  have returned := (List.mem_singleton_self
    (⟨[],check q x w,(false,w),[.inr .qualify]⟩ : WorldResult (Bool × World) (Tower.Tm m) (ℕ ⊕ Operation)))
  rw [← inspect_run] at returned
  exact ImplementationStudy.qualified_interpretation _ (joined_qualified m)
    ⟨ctx, (service_typing ..).mpr (inspect_typed .nil q)⟩ formed σ returned

def reviewPart : Option (Tower.Tm m) → Option (Tower.Tm m)
  | some (.pair _ (.pair _ rest)) => some rest
  | _ => none

/-- All six completed branches agree with the single independently
scoped review. Neither the earlier selection clock nor its events can
be reconstructed from this projection. -/
theorem six_reviews (q : Request) (a : Tower.Tm 0) (b : Tower.Tm 1)
    (s t : ProviderStrategies.Service) (w : World) (state : Bool) (branch : BranchTrace) :
    (reviewed q a b s t (checkService w.1 w.2)).map (reviewPart ∘ nativeResult) =
      let x := ProviderStrategies.ask s a
      let code := (inspect (n := 0) q).relabel Sum.inr
      List.replicate 6
        ((runWorldsAt (code.interpret (joined 0).handler (load x)) (state,w) branch).head?.map
          (·.answer)) := by
  dsimp only
  rw [← List.map_map, first_at_review, inspect_run]
  rfl

def approved : List (Tower.Tm 0) → Prop
  | [.pair d _] => d = decision true
  | _ => False

theorem realised (q : Request) (issuer reviewer : ValidatedCalculusLanguageDef)
    (birth current : Scope) (c : Candidate) (state : Bool) (branch : BranchTrace) :
    approved (results (joined 0).primitive
      (load (ProviderStrategies.ask (checkService issuer birth) (candidateTerm c)))
      ((inspect q).relabel Sum.inr) (state, reviewer, current) branch) ↔
      verdict q issuer reviewer birth current c = true := by
  rw [results, inspect_world]
  change checkService reviewer current .qualify
          (admissionArgument q (ProviderStrategies.ask (checkService issuer birth) (candidateTerm c))) =
        decision true ↔ _
  rw [service_decision]
  exact ⟨fun h => Option.some.inj (admissionVerdict_injective (NativeWireData.encode_injective h)),
    fun h => congrArg decision h⟩

section Combined

open NativeExamples (ground identityFamily context)

def checkBody (q : Request) (c : Candidate) : Code Tower.Head Operation n :=
  .sequenceSigma (.call .check (candidateTerm c)) (inspect q)

def bodyType : Tower.Tm n := .sigma D auditType

theorem body_formed (Γ : Tower.Ctx n) :
    FormationSensitive.Typing common.rules Γ bodyType
      (.head (.sort (.max Tower.zero (.max Tower.zero Tower.zero)))) :=
  .sigmaForm (data_typed _) (.sort _) (auditType_formed Γ) (.sort _) (.sorts _ _)

theorem body_typed (Γ : Tower.Ctx n) (q : Request) (c : Candidate) :
    Typing common.rules signature Γ (checkBody q c) bodyType :=
  .sequenceSigma (body_formed Γ) (.sort _)
    (.call (PolarizedNeed.OperationFormation.transfer
      (Atlas.StrategyTyping.wire_requirements common common_declarations) (operation_formed .check))
      (HOLNativeRelatorCompatibility.wire_typing (NativeWireData.encode_typing Γ _)))
    (inspect_typed Γ q)

def arm (tag : NativeExamples.Operation) (i : Fin 2) (q : Request) (c : Candidate) :
    Code Tower.Head Joined 2 :=
  .sequenceSigma (.call (.inl tag) (.var i)) ((checkBody q c).relabel Sum.inr)

def chooseArticle (q : Request) (a b : Candidate) : Code Tower.Head Joined 2 :=
  .choose (arm .markTrue 1 q a) (arm .markFalse 0 q b)

theorem choose_typed (q : Request) (a b : Candidate) :
    Judgment common.rules jointSignature context (chooseArticle q a b) (.sigma ground bodyType) := by
  have ctx := (OpaqueRelatorScopedComputation.source_judgments common.declarations).1.context
  have form : FormationSensitive.Typing common.rules context (.sigma ground bodyType)
      (.head (.sort (.max Tower.zero (.max Tower.zero (.max Tower.zero Tower.zero))))) :=
    .sigmaForm (.headType .legacyGround) (.sort _) (body_formed _) (.sort _) (.sorts _ _)
  constructor
  · exact ctx
  · apply Typing.choose
    · refine .sequenceSigma form (.sort _) ?_ ((service_typing ..).mpr (body_typed _ _ _))
      exact (old_typing context (.call .markTrue (.var 1)) _).mpr
        (.call (OpaqueRelatorScopedComputation.operation_formation common.declarations _) (.var 1))
    · refine .sequenceSigma form (.sort _) ?_ ((service_typing ..).mpr (body_typed _ _ _))
      exact (old_typing context (.call .markFalse (.var 0)) _).mpr
        (.call (OpaqueRelatorScopedComputation.operation_formation common.declarations _) (.var 0))

def checked (w : World) (c : Candidate) : Tower.Tm m :=
  NativeWireData.encode (checkedReply w.1 w.2 c)

def reviewedAnswer (w : World) (q : Request) (c : Candidate) (x : Tower.Tm m) : Tower.Tm m :=
  .pair x (.pair (checked w c) (check q (checked w c) w))

theorem both_choices (q : Request) (a b : Candidate)
    (σ : Sub Tower.Head 2 m) (state : Bool) (w : World) (path : BranchTrace) :
    runWorldsAt ((chooseArticle q a b).interpret (joined m).handler σ) (state,w) path =
      [⟨false :: path, reviewedAnswer w q a (σ 1), (true,w),
        [.inl 10, .inr .check, .inr .qualify]⟩,
       ⟨true :: path, reviewedAnswer w q b (σ 0), (false,w),
        [.inl 20, .inr .check, .inr .qualify]⟩] := by
  rw [ImplementationStudy.qualified_worlds _ (joined_qualified m)]
  simp only [chooseArticle, arm, checkBody, inspect, Code.relabel, Code.worlds, joined, replay,
    common, ImplementationStudy.Native.implementation, NativeExamples.primitiveWorlds, Slots.left,
    Slots.right, framed, Sum.elim_inr, Sum.elim_inl, WorldResult.frame,
    subst_admissionArgument, subst_var, candidateTerm, NativeWireData.subst_encode,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil]
  simp only [reviewedAnswer, checked, check, ← ProviderDeclaration.service_reply]
  rfl

/-- Both branches produce native, dependent data; this does not
assert that either one proves the object-language goal. -/
theorem native_answers_typed (q : Request) (a b : Candidate)
    {Γ : Tower.Ctx m} {σ : Sub Tower.Head 2 m}
    (formed : FormationSensitive.ContextFormation common.rules Γ)
    (env : FormationSensitive.CtxMor common.rules context Γ σ) (w : World) :
    FormationSensitive.Judgment common.rules Γ (reviewedAnswer w q a (σ 1))
        (subst σ (.sigma ground bodyType)) ∧
    FormationSensitive.Judgment common.rules Γ (reviewedAnswer w q b (σ 0))
        (subst σ (.sigma ground bodyType)) := by
  have preserve (row : WorldResult (Bool × World) (Tower.Tm m) (ℕ ⊕ Operation)) :=
    ImplementationStudy.qualified_interpretation (joined m)
      (joined_qualified m) (choose_typed q a b) formed env (state := (false, w)) (branch := [])
      (output := row)
  rw [both_choices] at preserve
  exact ⟨preserve _ (List.mem_cons_self ..),
    preserve _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

def approves : Tower.Tm m → Prop
  | .pair _ (.pair _ (.pair value _)) => value = NativeWireData.encode (admissionVerdict (some true))
  | _ => False

theorem approved_iff (q : Request) (c : Candidate) (w : World) (x : Tower.Tm m) :
    approves (reviewedAnswer w q c x) ↔
      RawInferenceService.validate w.1 w.2 q (RawInferenceService.evaluate w.1 w.2 c) = true := by
  have qualified := primitive_qualify (n := m) w.1 w.2 q (RawInferenceService.evaluate w.1 w.2 c)
  rw [ProviderDeclaration.service_spec] at qualified
  change checkService w.1 w.2 .qualify (admissionArgument q (checked w c)) =
    NativeWireData.encode (admissionVerdict (some true)) ↔ _
  rw [checked, checkedReply, Mettapedia.Machines.BranchLocalNeed.NeedReference.Produced.value.inj qualified]
  exact ⟨fun eq => Option.some.inj (admissionVerdict_injective
    (NativeWireData.encode_injective eq)), fun h => by rw [h]⟩

def authority : World := (MILCheckedChain.learned.target, scope)

theorem one_approved (x y : Tower.Tm m) :
    approves (reviewedAnswer authority acceptedCandidate.request acceptedCandidate x) ∧
    ¬ approves (reviewedAnswer authority acceptedCandidate.request rejectedCandidate y) := by
  rw [approved_iff, approved_iff]
  constructor
  · exact RawInferenceMILWorkload.mother_service_accepted scope
  · intro accepted
    have checked := ((RawInferenceService.validate_iff ..).mp accepted).2.2
    have wrong := RawInferenceMILWorkload.wrong_middle_packet_rejected
    rw [Mettapedia.GSLT.LanguageDef.InferenceCettaWire.encodeDefinition,
      Mettapedia.GSLT.LanguageDef.InferenceCettaWire.checkPacket_encode, Option.some.injEq] at wrong
    simp only [rejectedCandidate, authority, RawInferenceService.evaluate] at checked
    rw [RawInferenceMILWorkload.check_candidate, wrong] at checked
    cases checked

end Combined

end Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewImplementation
