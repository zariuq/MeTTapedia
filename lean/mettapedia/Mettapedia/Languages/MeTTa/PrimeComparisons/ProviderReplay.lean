module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderSemantics

/-!
# Retaining an open provider across a named revision

The two witnesses are an inspectable computation over the two-request
telescope and a closed second argument. The first request comes from
the selected theory binding. The validator uses the ordinary retained
premise protocol; no evaluator or heap is reconstructed.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderReplay
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open Presentation PolarizedNeed PolarizedNeedMachine
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory
open ProviderDeclaration
open Interface.ScopedPremiseContinuation
open Mettapedia.Machines Mettapedia.TypeTheory.NamedValueContexts

abbrev Key := Reference String Nat
abbrev Reading := StoreReadToken String Nat × Candidate
abbrev Word := List (ProviderSemantics.Answer × List Event)

def view (table : StoreReadToken String Nat → Candidate)
    (rev : RevisionEnvironment String Nat) (k : Key) : Reading :=
  let t := TransformLive.selected rev k
  (t, table t)

abbrev F : Judgments where
  Context := (n : Nat) × Tower.Ctx n
  Claim _ := Bool
  Witness {Γ} k := if k then {s : Code Γ.1 0 //
    ComputationTyping NativeWireData.rules signature Γ.2 Fin.elim0 Fin.elim0 s
      (.returns (.native pairType))}
    else {t : Tower.Tm Γ.1 // FormationSensitive.Typing NativeWireData.rules Γ.2 t
      NativeWireData.dataType}

abbrev Open := (⟨2, context⟩ : F.Context)
abbrev Closed := (⟨0, .nil⟩ : F.Context)
def first : Scope F.Context := Openings.empty.opened 0 Open
def partialWorld : Openings F.Context := Openings.empty.enter 0 Open
def last : Scope F.Context := partialWorld.opened 1 Closed
def both := partialWorld.enter 1 Closed

noncomputable section
open Classical

def saved (p : Policy) (k : Key) (initialView : Key → Reading) :
    Ticket F Key Reading Word :=
  Ticket.pair (F := F) k initialView partialWorld.read first last (p := true) (q := false)
    (show {s : Code 2 0 // ComputationTyping NativeWireData.rules signature context
      Fin.elim0 Fin.elim0 s (.returns (.native pairType))} from
        ⟨body p, body_typed p _ _⟩)
    (show {t : Tower.Tm 0 // FormationSensitive.Typing NativeWireData.rules .nil t
      NativeWireData.dataType} from ⟨candidateTerm rejectedCandidate, NativeWireData.encode_typing _ _⟩)
    (fun read f y => observations scope 96 (attest
      (.nativeApply (.nativeApply (.nativeLambda (.nativeLambda f.val))
        (candidateTerm read.2)) y.val)))
    ((histories p).map (fun h => (some (witness (reply (initialView k).2)), h)))
    (Openings.fresh_is_live .empty 0 Open)

theorem authorized (p : Policy) (k : Key) (old current : Key → Reading) (now : OpenScopes F.Context) :
    (saved p k old).Allows now current ↔ current k = old k ∧
      first.live now = true ∧ last.live now = true := by
  unfold saved
  erw [Ticket.pair_iff (F := F) (p := true) (q := false)]
  apply and_congr_right
  intro same
  rw [same]
  exact ⟨fun h => ⟨h.1, h.2.1⟩,
    fun h => ⟨h.1, h.2, attest_exact p (old k).2⟩⟩

theorem both_live : first.live both.read = true ∧ last.live both.read = true :=
  ⟨(Openings.enter_preserves_other partialWorld 1 Closed first (by decide)).trans
    (Openings.fresh_is_live .empty 0 Open), Openings.fresh_is_live ..⟩

/-- An installation can preserve every delivered input and still change
the live authority. A fresh call succeeds at the new cut. -/
theorem revision (p : Policy) (x : String) (now later : RevisionEnvironment String Nat)
    (table : StoreReadToken String Nat → Candidate)
    (changed : now.current x ≠ later.current x)
    (same : table ⟨x, now.current x⟩ = table ⟨x, later.current x⟩) :
    let a := view table now
    let b := view table later
    let key := Reference.live x
    report p (a key).2 = report p (b key).2 ∧
    ¬ (saved p key a).Allows both.read b ∧
    (saved p key b).Allows both.read b ∧
    (saved p (capture now x) a).Allows both.read b := by
  intro a b key
  simp only [authorized, both_live.1, both_live.2, and_true]
  exact ⟨congrArg (report p) same, fun e => changed (congrArg (fun v => v.1.revision) e.symm),
    by simp, rfl⟩

def atRevision (n : Nat) : RevisionEnvironment String Nat := ⟨fun _ => n⟩

/-- This receipt has already consumed the open computation, not the
second argument. The same telescope opened anew cannot complete it. -/
theorem resumption (p : Policy) (k : Key) (initialView : Key → Reading) :
    let t := saved p k initialView
    let again := (both.exit first.owner).enter first.owner.handle Open
    t.witness = observations scope 96 (attest (submit p (initialView k).2)) ∧
    t.Allows both.read initialView ∧
    ¬ t.Allows again.read initialView ∧
    ¬ t.Allows partialWorld.read initialView := by
  intro t again
  have stale : first.live again.read = false :=
    Openings.reopened_is_not_old both first (by decide) Open
  have absent : last.live partialWorld.read = false := by
    simp [last, partialWorld, Scope.live, Openings.read, Openings.opened, Openings.enter,
      Openings.empty]
  refine ⟨(attest_exact p (initialView k).2).symm, ?_⟩
  simp only [t, authorized, both_live.1, both_live.2, stale, absent, Bool.false_eq_true,
    and_false, false_and, and_true, not_false_eq_true]

/-- All resources in any finite exploration of an admitted call,
including nonterminal frontiers, have a typed publication path. -/
theorem live_execution (p : Policy) (k : Key) (old current : Key → Reading)
    (now : OpenScopes F.Context) (ok : (saved p k old).Allows now current)
    {fuel i : Nat} {m : PolarizedNeedProviderWorkload.Machine}
    (hit : getElem? (frontier scope fuel (attest (submit p (current k).2))) i = some m) :
    (saved p k old).witness = observations scope 96 (attest (submit p (current k).2)) ∧
    (∃ types, MachineTyping NativeWireData.rules signature .nil types m
      (.returns (.native attested))) ∧
    Relation.ReflTransGen (NeedCell.Publishes (Interface.Dependent.frames NativeWireData.rules)
      (Γ := FormationSensitiveContextual.empty NativeWireData.rules) [])
      (initial (attest (submit p (current k).2))).world.heap.lookup m.world.heap.lookup := by
  refine ⟨?_, TransformSharing.typed_frontier_of_typing (attest_typed p _) hit⟩
  rw [((authorized ..).mp ok).1]
  exact (resumption ..).1

/-- Erase just the native equality certificate, not the events or
the occurrence. This projection recovers the earlier request protocol. -/
def strip (a : ProviderSemantics.Answer) : ProviderSemantics.Answer :=
  match a with
  | some (.pair r (.refl _)) => some r
  | _ => none

theorem project_saved (p : Policy) (k : Key) (initialView : Key → Reading) :
    (saved p k initialView).witness.map (Prod.map strip id) = report p (initialView k).2 := by
  rw [(resumption ..).1, attest_exact, report_exact, List.map_map]
  rfl

theorem different_endpoints : reply acceptedCandidate ≠ reply rejectedCandidate := by
  unfold reply
  rw [accepted_reply_computed, rejected_reply_computed]
  intro eq
  have wires : acceptedReply = rejectedReply :=
    NativeWireData.encode_injective (Presentation.Tm.pair.inj eq).1
  revert wires
  decide +kernel

def articles (t : StoreReadToken String Nat) :=
  if t.revision = 0 then acceptedCandidate else rejectedCandidate

/-- A paused, shared, inspectable computation at two different
installations. Reopening a live reference changes the actual returned
endpoint. Pinning the reference keeps the original witness valid. -/
theorem installation (x : String) :
    let a := view articles (atRevision 0)
    let b := view articles (atRevision 1)
    let key := Reference.live x
    let old := saved .need key a
    let new := saved .need key b
    ProviderSemantics.inspect (body .need) = some .need ∧
    old.Allows both.read a ∧ ¬ old.Allows both.read b ∧
    new.Allows both.read b ∧ old.witness ≠ new.witness ∧
    (saved .need (capture (atRevision 0) x) a).Allows both.read b := by
  intro a b key old new
  refine ⟨(ProviderSemantics.read_back _ acceptedCandidate).1,
    (resumption ..).2.1, fun h => ?_, (resumption ..).2.1, fun e => ?_, ?_⟩
  · have eq := congrArg (fun r : Reading => r.1.revision) (((authorized ..).mp h).1)
    exact Nat.one_ne_zero eq
  · have hd := congrArg List.head? e
    change some (some (witness (reply acceptedCandidate)), _) =
      some (some (witness (reply rejectedCandidate)), _) at hd
    exact different_endpoints
      (Presentation.Tm.pair.inj (Option.some.inj (Prod.mk.inj (Option.some.inj hd)).1)).1
  · exact (authorized ..).mpr ⟨rfl, both_live⟩

open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.GSLT.LanguageDef.InferenceLanguageWire
open Mettapedia.GSLT.LanguageDef.InferenceCettaWire

/-- Only consume the first article. Failure to produce or decode an
article is not a negative decision of the checker. -/
def verdict (q : PolarizedNeedInferenceService.Request) :
    ProviderSemantics.Answer → Option Bool
  | some (.pair (.pair a _) (.refl _)) => do
    let raw ← NativeWireData.decode a
    RawInferenceService.validateWire MILCheckedChain.learned.target scope
      (.application "TowerInferenceAdmission" [RawInferenceService.encodeRequest q, raw])
  | _ => none

theorem issued (q : PolarizedNeedInferenceService.Request) (c : Candidate) :
    verdict q (some (witness (reply c))) =
      some (RawInferenceService.validate MILCheckedChain.learned.target scope q
        (RawInferenceService.evaluate MILCheckedChain.learned.target scope c)) := by
  simp [verdict, witness, reply, checkedReply]

theorem sound (q : PolarizedNeedInferenceService.Request) (c : Candidate)
    (accepted : verdict q (some (witness (reply c))) = some true) :
    q.scope = scope ∧ ∃ goal article, decodePattern q.goal = some goal ∧
      decodeRawProof c.article = some article ∧
      ∃ derivation : Derivation MILCheckedChain.learned.target goal,
        derivation.erase = article := by
  rw [issued] at accepted
  exact RawInferenceService.validate_sound _ _ _ _ (Option.some.inj accepted)

def query := RawInferenceMILWorkload.request scope MILCheckedChain.alice MILCheckedChain.bob

theorem decisions :
    verdict query (some (witness (reply acceptedCandidate))) = some true ∧
    verdict query (some (witness (reply rejectedCandidate))) = some false := by
  constructor
  · rw [issued]
    exact congrArg some (RawInferenceMILWorkload.mother_service_accepted scope)
  · unfold reply
    rw [rejected_reply_computed]
    simp [verdict, witness, rejectedReply]
    rw [Bool.eq_false_iff]
    intro h
    cases ((RawInferenceService.validate_iff ..).mp h).2.1

def review (word : Word) : List (Option Bool) :=
  word.map fun row => verdict query row.1

theorem bounded_decisions (x : String) :
    let k := Reference.live x
    let a := view articles (atRevision 0)
    let b := view articles (atRevision 1)
    review (observations scope 0 (attest (submit .need acceptedCandidate))) = [none] ∧
    review (saved .need k a).witness = [some true, some true] ∧
    review (saved .need k b).witness = [some false, some false] ∧
    ¬ (saved .need k a).Allows both.read b ∧
    (saved .need (capture (atRevision 0) x) a).Allows both.read b := by
  intro k a b
  refine ⟨rfl, ?_, ?_, (installation x).2.2.1, (installation x).2.2.2.2.2⟩
  · change [verdict query (some (witness (reply acceptedCandidate))),
      verdict query (some (witness (reply acceptedCandidate)))] = _
    rw [decisions.1]
  · change [verdict query (some (witness (reply rejectedCandidate))),
      verdict query (some (witness (reply rejectedCandidate)))] = _
    rw [decisions.2]

theorem same_question :
    acceptedCandidate.request = rejectedCandidate.request ∧
    ∃ goal article, decodePattern query.goal = some goal ∧
      decodeRawProof acceptedCandidate.article = some article ∧
      ∃ derivation : Derivation MILCheckedChain.learned.target goal,
        derivation.erase = article :=
  ⟨rfl, (sound _ _ decisions.1).2⟩

end

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderReplay
