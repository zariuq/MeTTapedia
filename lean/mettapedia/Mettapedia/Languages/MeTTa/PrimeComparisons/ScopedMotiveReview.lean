module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.DependentMotiveDemand
public import Mettapedia.Languages.MeTTa.PrimeComparisons.CertifiedReview

/-!
# Where to share a proof under a changing review policy

A branch carries a native identity elimination and an article to review.
The three clients memoize the reviewed result, fix only the branch,
or choose independently on each demand. The cut is a specific round
of the branch-local machine, not a source-level clock.
The check concerns the supplied article; the reflexivity witness in the
result concerns the native term. Neither certifies the other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ScopedMotiveReview

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open Presentation ScopedComputation ScopedActionTrace
open PolarizedNeed PolarizedNeed.Strategies PolarizedNeedMachine
open PolarizedNeedMachine.Settlement
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open NativeIndexedFamilies.Intrinsic (motiveLevel)
open ReviewImplementation (World authority data_typed)
open ProviderReview (D)
open DependentMotiveDemand (Context Input original expanded kind first second)

variable {n m : ℕ}

def witness (B : Tower.Tm n) : Tower.Tm (n + 1) :=
  .sigma D (.id (rename wk (rename wk B)) (.var 1) (.var 1))

def packet (B : Tower.Tm n) := Tm.sigma B (witness B)

def arm (x a : Tower.Tm n) : Code Tower.Head Operation n :=
  .sequenceSigma (.returnValue x)
    (.sequenceSigma (.call .qualify (rename wk a)) (.returnValue (.refl (.var 1))))

variable {Γ : Tower.Ctx n} {B x a : Tower.Tm n}

abbrev Has (Γ : Tower.Ctx n) (x A : Tower.Tm n) :=
  FormationSensitive.Typing common.rules Γ x A

abbrev witnessLevel := Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max Tower.zero motiveLevel
abbrev packetLevel := Mettapedia.TypeTheory.UniverseLevel.LevelExpr.max motiveLevel witnessLevel

theorem witness_formed (b : Has Γ B (.head (.sort motiveLevel))) :
    Has (Γ.snoc B) (witness B) (.head (.sort witnessLevel)) :=
  .sigmaForm (data_typed _) (.sort _)
    (.idForm b.weaken.weaken (.sort _) (.var 1) (.var 1)) (.sort _) (.sorts ..)

theorem packet_formed (b : Has Γ B (.head (.sort motiveLevel))) :
    Has Γ (packet B) (.head (.sort packetLevel)) :=
  .sigmaForm b (.sort _) (witness_formed b) (.sort _) (.sorts ..)

theorem arm_typed (b : Has Γ B (.head (.sort motiveLevel))) (h : Has Γ x B)
    (t : Has Γ a D) : Typing common.rules signature Γ (arm x a) (packet B) := by
  refine .sequenceSigma (packet_formed b) (.sort _) (.returnValue h) ?_
  refine .sequenceSigma (witness_formed b) (.sort _) ?_ (.returnValue (.reflIntro (.var 1)))
  exact .call (PolarizedNeed.OperationFormation.transfer
    (Atlas.StrategyTyping.wire_requirements common common_declarations)
    (operation_formed .qualify)) t.weaken

inductive Policy where
  | cache
  | revisit
  | renew
  deriving DecidableEq, Repr

abbrev Program (n : ℕ) := Computation Tower.Head Operation Operation n 0 0

def code (p : Code Tower.Head Operation n) : Program n :=
  compile some p

def client (x y a b : Tower.Tm n) : Policy → Program n
  | .cache => usePolicy byNeed (code (.choose (arm x a) (arm y b))) demandPair
  | .revisit => .choose (usePolicy byName (code (arm x a)) demandPair)
      (usePolicy byName (code (arm y b)) demandPair)
  | .renew => usePolicy byName (code (.choose (arm x a) (arm y b))) demandPair

def paired (B : Tower.Tm n) := Tm.sigma (packet B) (rename wk (packet B))

abbrev Checked (Γ : Tower.Ctx n) (p : Program n) (A : Tower.Tm n) :=
  ComputationTyping common.rules signature Γ Fin.elim0 Fin.elim0 p (.returns (.native A))

theorem client_typed {y b : Tower.Tm n}
    (f : Has Γ B (.head (.sort motiveLevel))) (h : Has Γ x B) (k : Has Γ y B)
    (s : Has Γ a D) (t : Has Γ b D) (p : Policy) :
    Checked Γ (client x y a b p) (paired B) := by
  have pairForm : ComputationFormation common.rules Γ (.returns (.native (paired B))) :=
    .returns (.native ⟨_,.sort _,.sigmaForm (packet_formed f) (.sort _)
      (packet_formed f).weaken (.sort _) (.sorts ..)⟩)
  have arg : ComputationFormation common.rules Γ (.returns (.native (packet B))) :=
    .returns (.native ⟨_,.sort _,packet_formed f⟩)
  have l := arm_typed f h s
  have r := arm_typed f k t
  cases p with
  | cache =>
    exact demand_typed some (packet_formed f) (.sort _) (.sorts ..) (.sort _)
      (.choose l r) (byNeed_typed arg pairForm)
  | revisit =>
    exact .choose
      (demand_typed some (packet_formed f) (.sort _) (.sorts ..) (.sort _)
        l (byName_typed arg pairForm))
      (demand_typed some (packet_formed f) (.sort _) (.sorts ..) (.sort _)
        r (byName_typed arg pairForm))
  | renew =>
    exact demand_typed some (packet_formed f) (.sort _) (.sorts ..) (.sort _)
      (.choose l r) (byName_typed arg pairForm)

abbrev Read (m : ℕ) := Operation → Tower.Tm m → Tower.Tm m
abbrev State (m : ℕ) := NeedMachine Tower.Head Operation Operation Empty Empty m

def startAt (p : Program n) (σ : Sub Tower.Head n m) : State m :=
  start ⟨n,0,0,p,σ,Fin.elim0,Fin.elim0⟩

def advance (f : Read m) (t : ℕ) (xs : List (State m)) : List (State m) :=
  NeedLocalSteps.runFrontier (extension (implementation f)) t xs

def receipts (s : State m) := (NeedReference.isHalted s, history s.world)

variable (x y a b : Tower.Tm n) (p : Policy) (σ : Sub Tower.Head n m) (f g : Read m)

/-- The first review has returned and the second choice, if any, is pending. -/
def cut := advance f 34 [startAt (client x y a b p) σ]

def finish := advance g 24 (cut x y a b p σ f)

def mark (i : Bool) : Log Operation := [.inl i, .inr .qualify]

theorem suspended :
    (cut x y a b p σ f).map receipts = [(false,mark false),(false,mark true)] := by
  cases p <;> run_tac ProviderDeclaration.byConversion

def bundle (x d : Tower.Tm m) : Tower.Tm m := .pair x (.pair d (.refl x))

def outcome (x y : Tower.Tm m) (h : Log Operation) : Reading Tower.Head Operation m :=
  ⟨.pair x y,h⟩

def predict (l r l' r' : Tower.Tm m) : Policy → List (Reading Tower.Head Operation m)
  | .cache => [outcome l l (mark false),outcome r r (mark true)]
  | .revisit => [outcome l l' (mark false ++ [.inr .qualify]),
      outcome r r' (mark true ++ [.inr .qualify])]
  | .renew => [outcome l l' (mark false ++ mark false),outcome l r' (mark false ++ mark true),
      outcome r l' (mark true ++ mark false),outcome r r' (mark true ++ mark true)]

def receive (x a : Tower.Tm n) (σ : Sub Tower.Head n m) (f : Read m) :=
  bundle (subst σ x) (f .qualify (subst (consSub (subst σ x) σ) (rename wk a)))

def view (s : State m) := (NeedReference.isHalted s,ScopedActionTrace.inspect s)

set_option maxHeartbeats 800000 in
theorem resumes :
    (finish x y a b p σ f g).map view =
      (predict (receive x a σ f) (receive y b σ f) (receive x a σ g) (receive y b σ g) p).map
        (fun r => (true,some r)) := by
  cases p <;> run_tac ProviderDeclaration.byConversion

theorem receive_eq :
    receive x a σ f = bundle (subst σ x) (f .qualify (subst σ a)) := by
  rw [receive,subst_consSub_rename_wk]

def watch (_ : Operation) := true

def trace (f : Read m) (t : ℕ) (xs : List (State m)) :=
  EffectOccurrences.trace watch (extension (implementation f)) t xs

def paid : Policy → ℕ
  | .cache => 2
  | .revisit => 4
  | .renew => 6

set_option maxHeartbeats 800000 in
theorem charges :
    ((trace f 34 [startAt (client x y a b p) σ]).length,
      (trace g 24 (cut x y a b p σ f)).length) =
      (2, paid p - 2) := by
  cases p <;> run_tac ProviderDeclaration.byConversion

theorem no_replay :
    (trace f 34 [startAt (client x y a b p) σ] ++ trace g 24 (cut x y a b p σ f)).Nodup ∧
      (EffectOccurrences.visible watch (finish x y a b p σ f g)).card = paid p := by
  have law := EffectOccurrences.resumed watch
    (extension (implementation (F := Empty) (U := Empty) f))
    (extension (implementation g)) 34 24
    (EffectOccurrences.initial_valid watch (s := startAt (client x y a b p) σ)
      (by simp [startAt,start,NeedReference.ReceiptGraph.SerialBound,NeedReference.ReceiptGraph.empty]))
  refine ⟨law.1,law.2.trans ?_⟩
  have h := Prod.mk.inj (charges x y a b p σ f g)
  change 0 + (trace f 34 [startAt (client x y a b p) σ]).length +
    (trace g 24 (cut x y a b p σ f)).length = paid p
  rw [h.1,h.2]
  cases p <;> rfl

theorem settled (next : Read m) (t : ℕ) :
    advance next t (finish x y a b p σ f g) = finish x y a b p σ f g := by
  apply NeedLocalSteps.runFrontier_halted
  have obs := resumes x y a b p σ f g
  have halted := congrArg (List.map Prod.fst) obs
  simp only [List.map_map,Function.comp_def,view] at halted
  rw [List.all_eq_true]
  intro s mem
  have yes := List.mem_map_of_mem (f := NeedReference.isHalted) mem
  rw [halted] at yes
  exact (List.mem_map.mp yes).choose_spec.2.symm

section Evidence

def ticket (r : Reply) : Tower.Tm n :=
  admissionArgument acceptedCandidate.request (NativeWireData.encode (RawInferenceService.encodeReply r))

theorem ticket_typed (Γ : Tower.Ctx n) (r : Reply) : Has Γ (ticket r) D :=
  HOLNativeRelatorCompatibility.wire_typing (admissionArgument_typed _
    (NativeWireData.encode_typing _ _))

def valid (w : World) (r : Reply) :=
  RawInferenceService.validate w.1 w.2 acceptedCandidate.request r

def decision (ok : Bool) : Tower.Tm m :=
  NativeWireData.encode (admissionVerdict (some ok))

theorem decision_injective : Function.Injective (decision (m := m)) := by
  intro b c eq
  exact Option.some.inj (admissionVerdict_injective (NativeWireData.encode_injective eq))

def reviewer (w : World) : Read m := ProviderDeclaration.checkService w.1 w.2

theorem reviewed (w : World) (r : Reply) :
    receive x (ticket r) σ (reviewer w) = bundle (subst σ x) (decision (valid w r)) := by
  rw [receive_eq, ticket,subst_admissionArgument,NativeWireData.subst_encode]
  apply congrArg (bundle _)
  have h := primitive_qualify (n := m) w.1 w.2 acceptedCandidate.request r
  rw [ProviderDeclaration.service_spec] at h
  exact NeedReference.Produced.value.inj h

end Evidence

variable {x y a b}

theorem instantiate (x : Tower.Tm n) :
    inst0 x (witness B) = Tm.sigma D (.id (rename wk B) (rename wk x) (rename wk x)) := by
  simp only [witness,inst0,subst,subst_liftSub_wk]
  rw [show subst (subst0 x) (rename wk B) = B from inst0_rename_wk ..]
  rfl

theorem bundle_typed (f : Has Γ B (.head (.sort motiveLevel))) (h : Has Γ x B)
    (t : Has Γ a D) : Has Γ (bundle x a) (packet B) := by
  apply FormationSensitive.Typing.pairIntro (packet_formed f) (.sort _) h
  rw [instantiate]
  refine .pairIntro (.sigmaForm (data_typed _)
    (.sort _) (.idForm f.weaken (.sort _) h.weaken h.weaken) (.sort _) (.sorts ..))
      (.sort _) t ?_
  change Has Γ (.refl x) (.id (inst0 a (rename wk B)) (inst0 a (rename wk x))
    (inst0 a (rename wk x)))
  rw [inst0_rename_wk,inst0_rename_wk]
  exact .reflIntro h

theorem packet_substitute :
    subst σ (packet B) = packet (subst σ B) := by
  simp only [packet,witness,subst,subst_liftSub_wk]
  rfl

theorem paired_substitute :
    subst σ (paired B) = paired (subst σ B) := by
  simp only [paired,subst,subst_liftSub_wk,packet_substitute]

theorem pair_typed {y : Tower.Tm n} (f : Has Γ B (.head (.sort motiveLevel)))
    (h : Has Γ x (packet B)) (k : Has Γ y (packet B)) :
    Has Γ (.pair x y) (paired B) := by
  apply FormationSensitive.Typing.pairIntro (.sigmaForm (packet_formed f) (.sort _)
    (packet_formed f).weaken (.sort _) (.sorts ..)) (.sort _) h
  rw [inst0_rename_wk]
  exact k

theorem predict_typed {l r u v : Tower.Tm n} (f : Has Γ B (.head (.sort motiveLevel)))
    (ll : Has Γ l (packet B)) (rr : Has Γ r (packet B)) (uu : Has Γ u (packet B))
    (vv : Has Γ v (packet B)) (q : Reading Tower.Head Operation n)
    (mem : q ∈ predict l r u v p) : Has Γ q.answer (paired B) := by
  cases p <;> simp only [predict,List.mem_cons,List.not_mem_nil,or_false] at mem
  · rcases mem with rfl|rfl <;> exact pair_typed f (by assumption) (by assumption)
  · rcases mem with rfl|rfl <;> exact pair_typed f (by assumption) (by assumption)
  · rcases mem with rfl|rfl|rfl|rfl <;> exact pair_typed f (by assumption) (by assumption)

section Identity

variable {Γ Δ : Context} (i : Input Γ) (c d : Reply) (s : Policy)
    (ρ : Δ ⟶ i.basedContext) (old now : World)

def program : Program i.basedContext.arity :=
  client (original i) (expanded i) (ticket c) (ticket d) s

theorem typed :
    Checked i.basedContext.raw (program i c d s) (paired (kind i)) :=
  client_typed (DependentMotiveDemand.formed i) i.nativeJ.typed
    (DependentMotiveDemand.expanded_typed i) (ticket_typed _ _) (ticket_typed _ _) s

def pause : List (State Δ.arity) :=
  advance (reviewer old) 34 [startAt (program i c d s) ρ.substitution]

theorem incomplete :
    (pause i c d s ρ old).map receipts = [(false,mark false),(false,mark true)] :=
  suspended _ _ _ _ _ _ _

def runBoth : List (State Δ.arity) :=
  advance (reviewer now) 24 (pause i c d s ρ old)

def rows :=
  predict (bundle (first i ρ) (decision (valid old c))) (bundle (second i ρ) (decision (valid old d)))
    (bundle (first i ρ) (decision (valid now c))) (bundle (second i ρ) (decision (valid now d))) s

theorem exact_replay :
    (runBoth i c d s ρ old now).map view =
    (rows i c d s ρ old now).map (fun r => (true,some r)) := by
  change (finish (original i) (expanded i) (ticket c) (ticket d) s
    ρ.substitution (reviewer old) (reviewer now)).map view = _
  rw [resumes,reviewed,reviewed,reviewed,reviewed]
  rfl

theorem review_count :
    (EffectOccurrences.visible watch (runBoth i c d s ρ old now)).card = paid s :=
  (no_replay _ _ _ _ _ _ _ _).2

theorem substituted (row : Reading Tower.Head Operation Δ.arity)
    (mem : row ∈ rows i c d s ρ old now) :
    Has Δ.raw row.answer (subst ρ.substitution (paired (kind i))) := by
  rw [paired_substitute]
  have ok : Has Δ.raw (subst ρ.substitution (kind i)) (.head (.sort motiveLevel)) :=
    (DependentMotiveDemand.formed i).substitute ρ.typed
  have one : Has Δ.raw (first i ρ) (subst ρ.substitution (kind i)) :=
    (DependentMotiveDemand.left i ρ).typed
  have two : Has Δ.raw (second i ρ) (subst ρ.substitution (kind i)) :=
    (DependentMotiveDemand.right i ρ).typed
  have verdict (b : Bool) : Has Δ.raw (decision b) D :=
    HOLNativeRelatorCompatibility.wire_typing (NativeWireData.encode_typing _ _)
  exact predict_typed s ok (bundle_typed ok one (verdict _)) (bundle_typed ok two (verdict _))
    (bundle_typed ok one (verdict _)) (bundle_typed ok two (verdict _)) row mem

open SharedJudgmentQuotientInterpretation (data admitted_iff_meaning)

def target (Δ : Context) : SharedJudgmentInterpretation.Context common Δ.arity := ⟨Δ.raw,Δ.formed⟩

theorem meaning (z : State Δ.arity) (member : z ∈ runBoth i c d s ρ old now) :
    let A := subst ρ.substitution (paired (kind i))
    ∃ row, view z = (true,some row) ∧
      ∃! sem, (data common).ty (target Δ) A sem ∧
        ∃! v, (data common).term (target Δ) row.answer A sem v := by
  have seen := List.mem_map_of_mem (f := view) member
  rw [exact_replay] at seen
  obtain ⟨row,mem,eq⟩ := List.mem_map.mp seen
  obtain ⟨T,ty,v,val⟩ := (admitted_iff_meaning (target Δ) _ _).mp
    ⟨Δ.formed,substituted i c d s ρ old now row mem⟩
  exact ⟨row,eq.symm,T,⟨ty,v,val,fun _ e => SharedJudgmentQuotientInterpretation.term_meaning_unique e val⟩,
    fun _ e => SharedJudgmentQuotientInterpretation.type_meaning_unique e.1 ty⟩

end Identity

/-- The good article and a candidate with a wrong intermediate premise. -/
def good : Reply := ⟨acceptedCandidate,.checked true⟩
def bad : Reply := ⟨rejectedCandidate,.checked false⟩

theorem approved_iff (w : World) (r : Reply) :
    valid w r = true ↔ CertifiedReview.allows w (RawInferenceService.encodeReply r) := by
  rw [CertifiedReview.allows,CertifiedReview.approvesReply_iff]
  simp [RawInferenceService.decode_encode_reply,valid]

theorem accepts : valid authority good = true :=
  (approved_iff ..).mpr CertifiedReview.good

theorem refuses : valid authority bad = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => CertifiedReview.bad ((approved_iff ..).mp h)

theorem changed_scope {w : World} (wrong : scope ≠ w.2) (c : Reply) : valid w c = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => wrong (CertifiedReview.scope_required ((approved_iff ..).mp h))

def revised : World := (authority.1, ⟨scope.authority,scope.revision + 1⟩)

theorem revoked (c : Reply) : valid revised c = false := changed_scope (by decide) _

end Mettapedia.Languages.MeTTa.PrimeComparisons.ScopedMotiveReview
