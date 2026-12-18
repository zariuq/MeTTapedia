module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.NeedCell
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.DependentFrames
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.PolarizedNeedProviderWorkload
public import Mettapedia.GSLT.Core.NonFactorization
public import Mettapedia.GSLT.Scope.WeightedReadout

/-!
# Where a provider is shared

The same native lambda is called at two distinct proof articles. Moving one
Need allocation across its binder preserves the returned proof articles but
changes both multiplicity and correlation. No evaluator is defined here.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.TransformSharing

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open Presentation PolarizedNeed PolarizedNeedMachine
open Mettapedia.GSLT.Core.NonFactorization
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory

/-- Two openings read the same provider cell; the argument at each
opening is the newly bound variable, not a closed-over constant. -/
def captured {n : Nat} : Computation Tower.Head Operation Event n 0 1 :=
  .nativeLambda (.nativeApply (.forceNeed 0) (.var 0))

def allocated {n : Nat} : Computation Tower.Head Operation Event n 0 0 :=
  .nativeLambda (.letNeed selectProvider (.nativeApply (.forceNeed 0) (.var 0)))

def outside : Source :=
  .letNeed selectProvider (.sequenceSigma
    (.nativeApply captured (candidateTerm acceptedCandidate))
    (.nativeApply captured (candidateTerm rejectedCandidate)))

def inside : Source :=
  .sequenceSigma (.nativeApply allocated (candidateTerm acceptedCandidate))
    (.nativeApply allocated (candidateTerm rejectedCandidate))

theorem captured_typed {n : Nat} (ctx : Tower.Ctx n)
    (values : Fin 0 → VTy Tower.Head n) (needs : Fin 1 → CTy Tower.Head n)
    (h : needs 0 = providerType) :
    ComputationTyping NativeWireData.rules signature ctx values needs captured providerType := by
  apply ComputationTyping.nativeLambda (data_formed ctx) (.returns (.native (data_formed _)))
  have f : ComputationTyping (Effect := Event) NativeWireData.rules signature
      (.snoc ctx NativeWireData.dataType) (weakenValueTypes values) (weakenNeedTypes needs)
      (.forceNeed 0) providerType := by
    have same : weakenNeedTypes needs 0 = providerType := by
      unfold weakenNeedTypes
      rw [h]
      rfl
    rw [← same]
    exact .forceNeed 0
  exact .nativeApply f (.var 0)

theorem allocated_typed {n : Nat} (ctx : Tower.Ctx n)
    (values : Fin 0 → VTy Tower.Head n) (needs : Fin 0 → CTy Tower.Head n) :
    ComputationTyping NativeWireData.rules signature ctx values needs allocated providerType := by
  apply ComputationTyping.nativeLambda (data_formed ctx) (.returns (.native (data_formed _)))
  apply ComputationTyping.letNeed (provider_type_formed _) (.returns (.native (data_formed _)))
    (selectProvider_typed _ _ _)
  have f : ComputationTyping (Effect := Event) NativeWireData.rules signature
      (.snoc ctx NativeWireData.dataType) (weakenValueTypes values)
      (extendNeedTypes providerType (weakenNeedTypes needs)) (.forceNeed 0) providerType := .forceNeed 0
  exact .nativeApply f (.var 0)

theorem same_judgment (ctx : Tower.Ctx 0) :
    ComputationTyping NativeWireData.rules signature ctx Fin.elim0 Fin.elim0 outside
        (.returns (.native pairType)) ∧
    ComputationTyping NativeWireData.rules signature ctx Fin.elim0 Fin.elim0 inside
        (.returns (.native pairType)) := by
  constructor
  · apply ComputationTyping.letNeed (provider_type_formed ctx)
      (.returns (.native (pair_type_formed ctx))) (selectProvider_typed ctx _ _)
    apply ComputationTyping.sequenceSigma (pair_type_formed ctx)
    · exact .nativeApply (captured_typed _ _ _ rfl) (NativeWireData.encode_typing _ _)
    · exact .nativeApply (captured_typed _ _ _ rfl) (NativeWireData.encode_typing _ _)
  · apply ComputationTyping.sequenceSigma (pair_type_formed ctx)
    · exact .nativeApply (allocated_typed _ _ _) (NativeWireData.encode_typing _ _)
    · exact .nativeApply (allocated_typed _ _ _) (NativeWireData.encode_typing _ _)

theorem open_keeps_capture (body : NativeBody Tower.Head Operation Event 0)
    (arg : Tower.Tm 0) (key : Fin body.k) :
    (body.open arg).needs key = body.needs key ∧
      (body.open arg).native ⟨0, Nat.zero_lt_succ body.n⟩ = arg := by
  simp [NativeBody.open]

set_option maxHeartbeats 600000 in
/-- These equalities concern the completed observations, not the number
of machine steps or the intermediate heaps. -/
theorem opened_observations :
    observations scope 96 outside = observations scope 64 sharedWorkload ∧
    observations scope 96 inside = observations scope 64 freshWorkload := by
  rw [shared_provider_correlates, fresh_provider_selects_independently]
  unfold expectedPair
  rw [← accepted_reply_computed, ← rejected_reply_computed]
  constructor
  · change ([(some (.pair _ _), [.selecting, .called false, .called false]),
      (some (.pair _ _), [.selecting, .called true, .called true])] :
      List (Option (Tower.Tm 0) × List Event)) = _
    simp only [subst, Fin.cases_zero, candidateTerm, NativeWireData.subst_encode,
      NativeWireData.decode_encode, Option.bind_some, RawInferenceService.evaluateWire_encode,
      Option.getD_some, checkedReply]
  · change ([(some (.pair _ _), [.selecting, .called false, .selecting, .called false]),
      (some (.pair _ _), [.selecting, .called false, .selecting, .called true]),
      (some (.pair _ _), [.selecting, .called true, .selecting, .called false]),
      (some (.pair _ _), [.selecting, .called true, .selecting, .called true])] :
      List (Option (Tower.Tm 0) × List Event)) = _
    simp only [subst, Fin.cases_zero, candidateTerm, NativeWireData.subst_encode,
      NativeWireData.decode_encode, Option.bind_some, RawInferenceService.evaluateWire_encode,
      Option.getD_some, checkedReply]

theorem completed :
    (frontier scope 96 outside).map NeedReference.isHalted = [true, true] ∧
    (frontier scope 96 inside).map NeedReference.isHalted = [true, true, true, true] := by
  constructor <;> rfl

def eventWord (s : Source) := (observations scope 96 s).map Prod.snd
def replies (s : Source) := ((observations scope 96 s).map Prod.fst).toFinset

theorem allocation_separates :
    replies outside = replies inside ∧
      [.selecting, .called false, .selecting, .called true] ∈ eventWord inside ∧
      [.selecting, .called false, .selecting, .called true] ∉ eventWord outside := by
  simp [eventWord, replies, opened_observations.1, opened_observations.2,
    shared_provider_correlates, fresh_provider_selects_independently]

theorem no_recovery : ¬ Factors replies eventWord := by
  refine NonTrivialFiber.not_factors ⟨outside, inside, allocation_separates.1, ?_⟩
  intro same
  exact allocation_separates.2.2 (same.symm ▸ allocation_separates.2.1)

universe u v w

/-- The origin of each resource is a closure with all three environments.
This projection is indexed by the actual reached branch; it cannot cross
product the alternatives from separately chosen source runs. -/
theorem provider_resources {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
    (X : Interface.Frames Tm Hom) {Γ : Obj} (K : EquationStore (Tm Γ))
    (ok : X.Solvable K) (s : Source) (fuel : Nat) (i : Nat)
    (m : PolarizedNeedProviderWorkload.Machine) (hit : getElem? (frontier scope fuel s) i = some m)
    (cell : NeedReference.CellId) :
    NeedCell.Tracked X K (initial s) m cell := by
  obtain ⟨start, mem, path⟩ := NeedCell.frontier_tracks X K
    (extension (primitive MILCheckedChain.learned.target scope)) ok cell fuel [initial s] m
      (List.mem_of_getElem? hit)
  obtain rfl := List.mem_singleton.mp mem
  exact path

/-- The converse fails even at the first allocation. Idling at the
empty slot satisfies its local laws, while letting the program take one
step must allocate the cell. -/
theorem resource_paths_do_not_schedule {Obj : Type u} {Tm : Obj → Type v}
    {Hom : Obj → Obj → Type w} (X : Interface.Frames Tm Hom) {Γ : Obj}
    (K : EquationStore (Tm Γ)) :
    let first := initial outside
    let cell := first.world.freshCell 0
    NeedCell.Tracked X K first first cell ∧
      first.world.heap.lookup cell = none ∧
      (frontier scope 1 outside).map (fun m => (m.world.heap.lookup cell).isSome) = [true] :=
  ⟨NeedCell.tracked_self .., rfl, rfl⟩

/-- The machine at each actual position, even on an unfinished frontier,
has both a well-typed control and heap and a single history of addressed
publications. The latter is not a typing derivation or a scheduler. -/
theorem typed_frontier_of_typing {s : Source} {A : Tower.Tm 0}
    (typed : ComputationTyping NativeWireData.rules signature .nil Fin.elim0 Fin.elim0 s
      (.returns (.native A)))
    {fuel i : Nat} {m : PolarizedNeedProviderWorkload.Machine}
    (hit : getElem? (frontier scope fuel s) i = some m) :
    (∃ types, MachineTyping NativeWireData.rules signature .nil types m
      (.returns (.native A))) ∧
    Relation.ReflTransGen (NeedCell.Publishes (Interface.Dependent.frames NativeWireData.rules)
      (Γ := FormationSensitiveContextual.empty NativeWireData.rules) [])
      (initial s).world.heap.lookup m.world.heap.lookup := by
  have reached := List.mem_of_getElem? hit
  constructor
  · have all : ∀ a ∈ [initial s], ∃ types, StoreExtends (fun _ => none) types ∧
        MachineTyping NativeWireData.rules signature .nil types a (.returns (.native A)) := by
      intro a mem
      obtain rfl := List.mem_singleton.mp mem
      refine ⟨_, .refl _, ?_⟩
      have closed : subst (Fin.elim0 : Sub Tower.Head 0 0) A = A := by
        have empty : (Fin.elim0 : Sub Tower.Head 0 0) = ids := funext fun i => Fin.elim0 i
        rw [empty, subst_ids]
      have init := source_closed_initial_typing (Δ := .nil) (native := Fin.elim0)
        typed (fun index => Fin.elim0 index) initialWorld rfl
      change MachineTyping _ _ _ _ (initial s) (.returns (.native (subst Fin.elim0 A))) at init
      rwa [closed] at init
    obtain ⟨types, _, valid⟩ := runFrontier_preservation
      (primitive_sound MILCheckedChain.learned.target scope .nil) fuel all reached
    exact ⟨types, valid⟩
  · let Δ := FormationSensitiveContextual.empty NativeWireData.rules
    let X := Interface.Dependent.frames NativeWireData.rules
    have ok : X.Solvable (a := Δ) [] := ⟨Δ, X.id Δ, by intro e mem; cases mem⟩
    obtain ⟨start, mem, path, _⟩ := NeedCell.frontier_joint X []
      (extension (primitive MILCheckedChain.learned.target scope)) ok fuel [initial s] m reached
    obtain rfl := List.mem_singleton.mp mem
    exact path

theorem typed_frontier {s : Source} (source : s = outside ∨ s = inside)
    {fuel i : Nat} {m : PolarizedNeedProviderWorkload.Machine}
    (hit : getElem? (frontier scope fuel s) i = some m) :
    (∃ types, MachineTyping NativeWireData.rules signature .nil types m
      (.returns (.native pairType))) ∧
    Relation.ReflTransGen (NeedCell.Publishes (Interface.Dependent.frames NativeWireData.rules)
      (Γ := FormationSensitiveContextual.empty NativeWireData.rules) [])
      (initial s).world.heap.lookup m.world.heap.lookup := by
  apply typed_frontier_of_typing _ hit
  rcases source with rfl | rfl
  · exact (same_judgment .nil).1
  · exact (same_judgment .nil).2

section Weights

variable {R : Type} [Semiring R]

/-- Charge a provider at selection, not at every use of its result.
The reward observes the ordered pair of provider identities. -/
def charge (w : Bool → R) (pay : Bool → Bool → R) : List Event → R
  | [.selecting, .called x, .called y] => w x * pay x y
  | [.selecting, .called x, .selecting, .called y] => w x * w y * pay x y
  | _ => 0

def total (w : Bool → R) (pay : Bool → Bool → R) (program : Source) :=
  ((eventWord program).map (charge w pay)).sum

theorem totals (w : Bool → R) (pay : Bool → Bool → R) :
    total w pay outside = w false * pay false false + w true * pay true true ∧
    total w pay inside =
      w false * w false * pay false false + (w false * w true * pay false true +
      (w true * w false * pay true false + w true * w true * pay true true)) := by
  simp [total, eventWord, opened_observations.1, opened_observations.2,
    shared_provider_correlates, fresh_provider_selects_independently, charge]

/-- Exact, including noncommutative weights. A constant reward can hide
correlation even when an observer of the pair can recover it. -/
theorem all_rewards_iff (w : Bool → R) :
    (∀ pay, total w pay outside = total w pay inside) ↔
      (∀ i, w i * w i = w i) ∧ (∀ i j, i ≠ j → w i * w j = 0) := by
  have both : ∀ b : Bool, b ∈ ({false, true} : Finset Bool) := by decide
  have law := Mettapedia.GSLT.Scope.WeightedReadout.reuse_iff {false, true} w
  simpa only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
    Finset.sum_singleton, both, true_implies, add_assoc, (totals _ _).1, (totals _ _).2] using law

theorem deterministic_weights_agree (pay : Bool → Bool → Nat) :
    total (fun b => if b then 1 else 0) pay outside =
    total (fun b => if b then 1 else 0) pay inside := by
  refine (all_rewards_iff _).mpr ⟨?_, ?_⟩ pay
  · intro i; cases i <;> decide
  · intro i j h; cases i <;> cases j <;> first | contradiction | decide

theorem counting_separates :
    total (fun _ => 1) (fun _ _ => 1) outside = (2 : Nat) ∧
    total (fun _ => 1) (fun _ _ => 1) inside = (4 : Nat) := by
  rw [(totals _ _).1, (totals _ _).2]
  decide

/-- A normalized weight makes the total mass test blind to the
distinction; the mixed-pair payoff still detects it. -/
theorem normalized_mass (w : Bool → R) (unit : w false + w true = 1) :
    total w (fun _ _ => 1) outside = 1 ∧ total w (fun _ _ => 1) inside = 1 := by
  rw [(totals _ _).1, (totals _ _).2]
  simp only [mul_one]
  exact ⟨unit, by rw [← add_assoc, ← mul_add, ← mul_add, unit, mul_one, mul_one, unit]⟩

theorem fair_coin_separates :
    let payoff := fun a b : Bool => if a = b then (0 : ℚ) else 1
    total (fun _ => 1/2) payoff outside = 0 ∧ total (fun _ => 1/2) payoff inside = 1/2 := by
  dsimp only
  rw [(totals _ _).1, (totals _ _).2]
  norm_num

end Weights

end Mettapedia.Languages.MeTTa.PrimeComparisons.TransformSharing
