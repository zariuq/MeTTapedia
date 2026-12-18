module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.NativeActionExecution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedActionDemand
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.SharedJudgmentQuotientRetainedSemantics
public import Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement

/-!
# Typed demand in the common declaration-based interpretation

Use a first-class policy on the translated producer, and compare its
completed worlds with independently executed strict bindings. For a
formed context and well-typed substitution every returned term has
a meaning at its actual dependent type in the same interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.NativeDemandExecution

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement (Strategy)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment
open Presentation ScopedComputation ScopedActionTrace
open PolarizedNeed PolarizedNeed.Strategies PolarizedNeedMachine PolarizedNeedMachine.Settlement
open NativeActionExecution

variable {n m v k : ℕ}

def select : Strategy → Computation Tower.Head Op Op n v k
  | .eager => byValue
  | .lazy => byNeed
  | .resample => byName

def source (c : Code Tower.Head Op n) : Strategy → Code Tower.Head Op n
  | .lazy | .eager => reuse c
  | .resample => repeatCall c

def pair (c : Code Tower.Head Op n) (s : Strategy) : Computation Tower.Head Op Op n v k :=
  usePolicy (select s) (compile some c) demandPair

def machine (c : Code Tower.Head Op n) (s : Strategy) (σ : Sub Tower.Head n m) :
    Closure Tower.Head Op Op m :=
  ⟨n,0,0,pair c s,σ,Fin.elim0,Fin.elim0⟩

abbrev api (m : ℕ) := implementation (F := Empty) (U := Empty) (answer (m := m))

theorem follows (s : Strategy) (c : Code Tower.Head Op n) (σ : Sub Tower.Head n m) :
    Realizes (api m) (machine c s σ) (plan some answer σ (source c s)) := by
  obtain ⟨need, strict, name⟩ :=
    policies (F := Empty) (U := Empty) some answer c σ Fin.elim0 Fin.elim0
  cases s with
  | eager => exact strict
  | lazy => exact need
  | resample => exact name

def compare (c : Code Tower.Head Op n) (s : Strategy)
    (σ : Sub Tower.Head n m) (fuel : ℕ) (u : Bool) (b : BranchTrace) :=
  (run (api m) (machine c s σ) fuel).map (decode enact u b)

/-- The stateful implementation on the same declarations, including
the order of effects and of success occurrences. -/
theorem full (s : Strategy) (c : Code Tower.Head Op n) (σ : Sub Tower.Head n m) :
    ∃ cut, ∀ fuel ≥ cut,
      (run (api m) (machine c s σ) fuel).all NeedReference.isHalted = true ∧
        ∀ u b, compare c s σ fuel u b =
          (runWorldsAt ((source c s).interpret (common.execution m).handler σ) u b).map some := by
  obtain ⟨cut, h⟩ := realizes_worlds (native m) _ _ (follows s c σ)
  obtain ⟨same, _⟩ := (ImplementationStudy.satisfies_iff ..).mp (common_execution m)
  refine ⟨cut, fun fuel enough => ⟨(h fuel enough).1,fun u b => ?_⟩⟩
  rw [Code.interpret_worlds _ _ same]
  exact (h fuel enough).2.1 u b

variable {Γ : Tower.Ctx n} {B : Tower.Tm n} {u z : Tower.Head}
    {c : Code Tower.Head Op n}

theorem source_admitted (s : Strategy)
    (b : FormationSensitive.Typing common.rules Γ B (.head u))
    (hu : common.rules.isUniverse u) (join : common.rules.join u u z)
    (hz : common.rules.isUniverse z) (ok : Judgment common.rules NativeExamples.signature Γ c B) :
    Judgment common.rules NativeExamples.signature Γ (source c s) (.sigma B (rename wk B)) := by
  obtain ⟨single,twice⟩ := source_pair_typing b hu join hz ok.typing
  refine ⟨ok.context,?_⟩
  cases s <;> first | exact single | exact twice

theorem target_admitted (s : Strategy)
    (b : FormationSensitive.Typing common.rules Γ B (.head u))
    (hu : common.rules.isUniverse u) (join : common.rules.join u u z)
    (hz : common.rules.isUniverse z) (ok : Judgment common.rules NativeExamples.signature Γ c B)
    (Δ : Fin v → VTy Tower.Head n) (Ξ : Fin k → CTy Tower.Head n) :
    ComputationTyping common.rules NativeExamples.signature Γ Δ Ξ (pair c s)
      (.returns (.native (.sigma B (rename wk B)))) := by
  have data : NativeFormation common.rules Γ B := ⟨_,hu,b⟩
  have result : ComputationFormation common.rules Γ
      (.returns (.native (.sigma B (rename wk B)))) :=
    .returns (.native ⟨_,hz,.sigmaForm b hu b.weaken hu join⟩)
  apply demand_typed some b hu join hz ok.typing
  cases s with
  | eager => exact byValue_typed (.native data) result
  | lazy => exact byNeed_typed (.returns (.native data)) result
  | resample => exact byName_typed (.returns (.native data)) result

open SharedJudgmentQuotientInterpretation (data admitted_iff_meaning)

theorem meaning (s : Strategy)
    (b : FormationSensitive.Typing common.rules Γ B (.head u))
    (hu : common.rules.isUniverse u) (join : common.rules.join u u z)
    (hz : common.rules.isUniverse z) (ok : Judgment common.rules NativeExamples.signature Γ c B)
    (target : SharedJudgmentInterpretation.Context common m)
    {σ : Sub Tower.Head n m} (env : FormationSensitive.CtxMor common.rules Γ target.raw σ) :
    ∃ cut, ∀ fuel ≥ cut, ∀ state branch, ∀ output ∈ compare c s σ fuel state branch,
      ∃ row, output = some row ∧
        ∃! semType, (data common).ty target (subst σ (.sigma B (rename wk B))) semType ∧
          ∃! value, (data common).term target row.answer (subst σ (.sigma B (rename wk B))) semType value := by
  obtain ⟨cut, h⟩ := full s c σ
  refine ⟨cut, fun fuel enough state branch output mem => ?_⟩
  rw [(h fuel enough).2 state branch] at mem
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp mem
  have judgment := ImplementationStudy.qualified_interpretation (common.execution m)
    (common_execution m) (source_admitted s b hu join hz ok) target.formed env member
  obtain ⟨T, ty, x, val⟩ := (admitted_iff_meaning target _ _).mp judgment
  exact ⟨row,rfl,T,⟨ty,x,val,fun _ h => SharedJudgmentQuotientInterpretation.term_meaning_unique h val⟩,
    fun _ e => SharedJudgmentQuotientInterpretation.type_meaning_unique e.1 ty⟩

section Controls

open NativeExamples (ground identityFamily first older newer context)
open DeclarationBased

abbrev Y := Tm.sigma ground identityFamily

theorem example_formation :
    FormationSensitive.Typing common.rules context Y
      (.head (.sort (.max Tower.zero Tower.zero))) :=
  .sigmaForm (.headType .legacyGround) (.sort _)
    (.idForm (.headType .legacyGround) (.sort _) (.var 0) (.var 0)) (.sort _) (.sorts _ _)

theorem example_source :
    Judgment common.rules NativeExamples.signature context NativeExamples.source Y :=
  (OpaqueRelatorScopedComputation.source_judgments common.declarations).2

theorem example_target (s : Strategy) :
    ComputationTyping common.rules NativeExamples.signature context Fin.elim0 Fin.elim0
      (pair NativeExamples.source s) (.returns (.native (.sigma Y (rename wk Y)))) :=
  target_admitted s example_formation (.sort _) (.sorts _ _) (.sort _) example_source _ _

def pack (x : Tower.Tm m) : Tower.Tm m := .pair x (.refl x)

def readValue : Option (WorldResult Bool (Tower.Tm m) ℕ) → Option (Tower.Tm m × List ℕ)
  | some row => some (row.answer,row.intents)
  | none => none

def shared (x y : Tower.Tm m) : List (Option (Tower.Tm m × List ℕ)) :=
  [some (Tm.pair (pack x) (pack x),[10,30]),
   some (Tm.pair (pack y) (pack y),[20,40])]

def renewed (x y : Tower.Tm m) : List (Option (Tower.Tm m × List ℕ)) :=
  [some (Tm.pair (pack x) (pack x),[10,30,10,30]),
   some (Tm.pair (pack x) (pack y),[10,30,20,40]),
   some (Tm.pair (pack y) (pack x),[20,40,10,30]),
   some (Tm.pair (pack y) (pack y),[20,40,20,40])]

def expected (x y : Tower.Tm m) : Strategy → List (Option (Tower.Tm m × List ℕ))
  | .eager | .lazy => shared x y
  | .resample => renewed x y

theorem measured (s : Strategy) (σ : Sub Tower.Head 2 m) :
    ∃ cut, ∀ fuel ≥ cut, ∀ u b,
      (compare NativeExamples.source s σ fuel u b).map readValue = expected (σ 1) (σ 0) s := by
  obtain ⟨cut, h⟩ := full s NativeExamples.source σ
  refine ⟨cut, fun fuel enough u b => ?_⟩
  rw [(h fuel enough).2 u b]
  cases s <;> rfl

theorem charged (s : Strategy) (σ : Sub Tower.Head 2 m) :
    ∃ cut, ∀ fuel ≥ cut,
      (EffectOccurrences.visible (fun _ => true)
        (run (api m) (machine NativeExamples.source s σ) fuel)).card =
          if s = .resample then 12 else 4 := by
  obtain ⟨cut, h⟩ := (follows s NativeExamples.source σ).exact
  refine ⟨cut, fun fuel enough => ?_⟩
  rw [(h fuel enough).2.2]
  cases s <;> rfl

theorem different_runs (σ : Sub Tower.Head 2 m) :
    ∃ cut, ∀ fuel ≥ cut, ∀ u b,
      compare NativeExamples.source .lazy σ fuel u b ≠
        compare NativeExamples.source .resample σ fuel u b := by
  obtain ⟨a,sharedRun⟩ := measured .lazy σ
  obtain ⟨d,freshRun⟩ := measured .resample σ
  refine ⟨max a d,fun fuel enough u b eq => ?_⟩
  have same := congrArg (List.map readValue) eq
  rw [sharedRun fuel ((le_max_left ..).trans enough), freshRun fuel ((le_max_right ..).trans enough)] at same
  exact (by decide : (2 : ℕ) ≠ 4) (congrArg List.length same)

/-- Even the two distinct variables may be identified at use.
For that instance all four by-name pairs have equal components.
Their event words still distinguish the four occurrences. -/
theorem equal_input (x : Tower.Tm m) :
    (renewed x x).map (fun r => r.map Prod.fst) =
      List.replicate 4 (some (Tm.pair (pack x) (pack x))) ∧
    ((renewed x x).map (fun r => r.map Prod.snd)).Nodup := by
  refine ⟨rfl, ?_⟩
  simp [renewed,List.nodup_cons]

theorem inherited_operations (σ : Sub Tower.Head 2 m) :
    ∃ cut, ∀ fuel ≥ cut, ∀ u b,
      ((compare NativeExamples.source .resample σ fuel u b).map
        (fun r => ((readValue r).map (fun x => x.2.length)).getD 0)).sum = 16 ∧
      (EffectOccurrences.visible (fun _ => true)
        (run (api m) (machine NativeExamples.source .resample σ) fuel)).card = 12 := by
  obtain ⟨a, read⟩ := measured .resample σ
  obtain ⟨d, paid⟩ := charged .resample σ
  refine ⟨max a d,fun fuel enough u b => ⟨?_, paid fuel ((le_max_right ..).trans enough)⟩⟩
  let len : Option (Tower.Tm m × List ℕ) → ℕ := fun r => (r.map (fun x => x.2.length)).getD 0
  have observed := congrArg (fun rows => (rows.map len).sum)
    (read fuel ((le_max_left ..).trans enough) u b)
  rw [List.map_map] at observed
  exact observed

end Controls

end Mettapedia.Languages.MeTTa.PrimeComparisons.NativeDemandExecution
