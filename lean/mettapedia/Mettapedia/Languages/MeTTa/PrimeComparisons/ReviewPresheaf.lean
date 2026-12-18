module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewImplementation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationPresheaf
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.SharedJudgmentQuotientInterpretation

/-!
# Operational records for the typed review client

A native variable and a malformed payload both fail to decode now.
Only the variable can become a checked reply after substitution. A
representation for open computation has to respect this asymmetry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewPresheaf

open _root_.CategoryTheory Opposite
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
open Mettapedia.Languages.MeTTa.PrimeCandidates
open DeclarationBased SharedJudgmentFragment
open Presentation FormationSensitiveContextual ScopedComputation
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open ReviewImplementation

abbrev source : Context common.rules :=
  ⟨1, input, .snoc .nil (data_typed _) (.sort _)⟩

abbrev closed := FormationSensitiveContextual.empty common.rules

def fill (x : Wire) : closed ⟶ source :=
  ⟨load (NativeWireData.encode x), by
    intro i
    exact Fin.cases
      (HOLNativeRelatorCompatibility.wire_typing (NativeWireData.encode_typing .nil x))
      (fun j => Fin.elim0 j) i⟩

abbrev handlers := fun n => (joined n).handler

def client (x : Tower.Tm 1) (typed : ProviderReview.Ty input x NativeWireData.dataType) :
    Admitted jointSignature source where
  code := .call (.inr .qualify) (admissionArgument acceptedCandidate.request x)
  type := NativeWireData.dataType
  typed := (service_typing input (.call .qualify _) _).mpr
    (.call (PolarizedNeed.OperationFormation.transfer
      (Atlas.StrategyTyping.wire_requirements common common_declarations) (operation_formed .qualify))
      (HOLNativeRelatorCompatibility.wire_typing (admissionArgument_typed acceptedCandidate.request typed)))

def hole := client (.var 0) (.var 0)

def literal (x : Wire) := client (NativeWireData.encode x) (NativeWireData.encode_typing _ _)

def broken := literal (.symbol "no reply")

def reports := Admitted.evaluate common.rules jointSignature handlers

def observe {Γ : Context common.rules} (x : Admitted jointSignature Γ) (w : World) :=
  reports Γ x (false,w) []

def actual (w : World) (x : Tower.Tm 0) : Tower.Tm 0 :=
  ProviderDeclaration.checkService w.1 w.2 .qualify
    (admissionArgument acceptedCandidate.request x)

theorem at_fill (w : World) (x : Wire) :
    observe (Admitted.reindex (fill x) hole) w =
      [⟨[],actual w (NativeWireData.encode x),(false,w),[.inr .qualify]⟩] := by
  change runWorldsAt (Code.interpret _ ids (Code.substitute _ _)) _ _ = _
  rw [Code.interpret_substitute, subComp_ids_left]
  simp only [hole, client, Code.interpret, subst_admissionArgument]
  rfl

theorem missing {n} (q : Request) (i : Fin n) :
    NativeWireData.decode (admissionArgument q (.var i)) = none := by
  simp [admissionArgument, NativeWireData.decode, NativeWireData.decodeList, NativeWireData.encode]

private theorem broken_result {n : ℕ} (q : Request) (w : World) :
    ProviderDeclaration.checkService w.1 w.2 .qualify
      (admissionArgument q (NativeWireData.encode (n := n) (.symbol "no reply"))) =
      NativeWireData.encode (admissionVerdict none) := by
  simp only [ProviderDeclaration.checkService, primitive, admissionArgument_encode,
    NativeWireData.decode_encode, Option.bind_some, RawInferenceService.validateWire,
    RawInferenceService.decode_encode_request, RawInferenceService.decodeReply]
  rfl

private theorem hole_result {n : ℕ} (q : Request) (w : World) (i : Fin n) :
    ProviderDeclaration.checkService w.1 w.2 .qualify (admissionArgument q (.var i)) =
      NativeWireData.encode (admissionVerdict none) := by
  simp only [ProviderDeclaration.checkService, primitive, missing, Option.bind_none]

theorem now_equal : reports source hole = reports source broken := by
  funext state path
  change runWorldsAt (Code.interpret _ ids _) _ _ = runWorldsAt (Code.interpret _ ids _) _ _
  simp only [hole, broken, literal, client, Code.interpret, subst_ids, handlers, joined, replay,
    Sum.elim_inr, Program.focus, runWorldsAt, hole_result, broken_result]

theorem broken_at_fill (w : World) (x : Wire) :
    observe (Admitted.reindex (fill x) broken) w =
      [⟨[],NativeWireData.encode (admissionVerdict none),(false,w),[.inr .qualify]⟩] := by
  change runWorldsAt (Code.interpret _ ids (Code.substitute _ _)) _ _ = _
  rw [Code.interpret_substitute, subComp_ids_left]
  simp only [broken, literal, client, Code.interpret, subst_admissionArgument,
    NativeWireData.subst_encode, handlers, joined, replay, Sum.elim_inr, Program.focus, runWorldsAt,
    broken_result, List.map_cons, List.map_nil]

theorem accepted_value :
    actual authority (NativeWireData.encode acceptedReply) = ProviderReview.decision true := by
  have ok := RawInferenceMILWorkload.mother_service_accepted scope
  have result := ProviderReview.service_decision acceptedCandidate.request
    MILCheckedChain.learned.target MILCheckedChain.learned.target scope scope acceptedCandidate
  rw [ProviderReview.first_issued, accepted_reply_computed] at result
  change ProviderReview.verdict acceptedCandidate.request MILCheckedChain.learned.target
    MILCheckedChain.learned.target scope scope acceptedCandidate = true at ok
  rw [ok] at result
  exact result

theorem separated :
    observe (Admitted.reindex (fill acceptedReply) hole) authority ≠
      observe (Admitted.reindex (fill acceptedReply) broken) authority := by
  rw [at_fill, broken_at_fill, accepted_value]
  intro eq
  have answer := congrArg WorldResult.answer (List.cons.inj eq).1
  have conflict := admissionVerdict_injective (NativeWireData.encode_injective answer)
  cases conflict

open Mettapedia.CategoryTheory.ObservationPresheaf

theorem records_differ :
    (represent reports).app (op source) hole ≠ (represent reports).app (op source) broken := by
  intro eq
  have observed := (same_iff reports source _ _).mp eq closed (fill acceptedReply)
  exact separated (congrFun (congrFun observed (false,authority)) [])

theorem no_present_recovery :
    ¬ ∃ decode : Admitted.Readings (R := common.rules) (Bool × World) (ℕ ⊕ Operation) source →
        Admitted.Readings (R := common.rules) (Bool × World) (ℕ ⊕ Operation) closed,
      ∀ p : Admitted jointSignature source,
        decode (reports source p) = reports closed (Admitted.reindex (fill acceptedReply) p) := by
  rintro ⟨decode, ok⟩
  have same := congrArg decode now_equal
  rw [ok, ok] at same
  exact separated (congrFun (congrFun same (false,authority)) [])

theorem not_natural : ¬ Admitted.Commutes handlers (fill acceptedReply).substitution := by
  intro h
  have commute (p : Admitted jointSignature source) :
      observe (Admitted.reindex (fill acceptedReply) p) authority =
        (observe p authority).map (Mettapedia.GSLT.Dynamics.ContextualWorldSequencing.WorldResult.mapAnswer
          (subst (fill acceptedReply).substitution)) := by
    change runWorldsAt (Code.interpret _ ids (p.code.substitute _)) _ _ = _
    rw [Code.interpret_substitute, subComp_ids_left]
    exact (Admitted.run_subst_iff _ _).mpr h _ _ _
  apply separated
  rw [commute, commute, observe, observe, now_equal]

def byProjection (x : Wire) : closed ⟶ source :=
  ⟨load (.snd (HOLNativeRelatorCompatibility.mixedPayload x)), by
    intro i
    exact Fin.cases (Common.projected x).typed (fun j => Fin.elim0 j) i⟩

theorem at_projection (x : Wire) (w : World) :
    observe (Admitted.reindex (byProjection x) hole) w =
      [⟨[],NativeWireData.encode (admissionVerdict none),(false,w),[.inr .qualify]⟩] := by
  change runWorldsAt (Code.interpret _ ids (Code.substitute _ _)) _ _ = _
  rw [Code.interpret_substitute, subComp_ids_left]
  have bad {n : ℕ} (q : Request) (x : Tower.Tm n) :
      NativeWireData.decode (admissionArgument q (.snd x)) = none := by
    simp [admissionArgument, NativeWireData.decode, NativeWireData.decodeList, NativeWireData.encode]
  simp only [hole, client, Code.interpret, subst_admissionArgument, subst_var, byProjection, load,
    Fin.cases_zero, handlers, joined, replay, Sum.elim_inr, Program.focus, runWorldsAt,
    ProviderDeclaration.checkService, primitive, bad, Option.bind_none, List.map_cons, List.map_nil]

theorem operational_boundary :
    observe (Admitted.reindex (fill acceptedReply) hole) authority ≠
      observe (Admitted.reindex (byProjection acceptedReply) hole) authority := by
  rw [at_projection, ← broken_at_fill _ acceptedReply]
  exact separated

theorem quotient_identifies (x : Wire) :
    (quotientProjection common.rules).map (fill x) =
      (quotientProjection common.rules).map (byProjection x) := by
  apply (quotientProjection_map_eq_iff ..).mpr
  intro i
  exact Fin.cases (Relation.EqvGen.symm _ _ (Common.projected_converts_result x))
    (fun j => Fin.elim0 j) i

/-- This particular consumer cannot come from a natural semantics over
the native conversion quotient, even with arbitrary decoding at the
closed context. -/
theorem no_quotient_semantics (Q : (quotientContext common.rules)ᵒᵖ ⥤ Type)
    (sem : Admitted.programs common.rules jointSignature ⟶
      (quotientProjection common.rules).op ⋙ Q)
    (read : Q.obj (op ((quotientProjection common.rules).obj closed)) →
      Admitted.Readings (R := common.rules) (Bool × World) (ℕ ⊕ Operation) closed) :
    ¬ ∀ p : Admitted jointSignature closed, read (sem.app (op closed) p) = reports closed p := by
  intro enough
  have equation (σ : closed ⟶ source) :
      sem.app (op closed) (Admitted.reindex σ hole) =
        Q.map ((quotientProjection common.rules).map σ).op (sem.app (op source) hole) :=
    NatTrans.naturality_apply sem σ.op hole
  apply operational_boundary
  unfold observe
  rw [← enough, ← enough, equation, equation, quotient_identifies]

end Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewPresheaf
