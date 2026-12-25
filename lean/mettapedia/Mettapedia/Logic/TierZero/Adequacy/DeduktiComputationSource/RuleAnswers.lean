module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleSorts
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.WrittenTerms
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
import all Init.Data.Repr

/-!
# What the kernel answers about rewrite rules
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

/-! ## Texts in two parts -/

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (Instances Reading readings closed_iff_readings)
open ParametricDecode (Declarations)
open ParametricSource (objects)

section Parts
variable {H : Sorts} {k : Declarations H} {V : Type} [DecidableEq V] {B : Frame (objects k V)}
  {D : Query (table (declared k.judgments) (claims H)) B → Prop}

set_option smartUnfolding false in
/-- An inference of a text holds in every set that is closed under the text. -/
theorem holds_of_closed (fit : fits k = true) (closed : (pageOf k).Closed B D) (C : GuardedPremises.Interpretation B)
    {r : Reading k} (mem : r ∈ found k) : r.Holds B C D :=
  ((closed_iff_readings (readings_found (accepted_of_fits fit)) B C D).mp ((closedOf_split (inferences k) C
    (ofClaims_of_fits fit) _).mp (((pageOf k).closed_logic B C D).mpr closed))).2 r mem

/-- A part of a text that fits, fits. -/
theorem fits_part (fit : fits k = true) {places : List Nat} (inside : ∀ i ∈ places, i < k.rules.length) :
    fits (withRules k (part k.rules places)) = true := by
  refine fits_of_found (accepted_part (accepted_of_fits fit) inside) fun r mem => ?_
  rw [found_part (accepted_of_fits fit) inside] at mem
  obtain ⟨r, there, rfl⟩ := List.mem_map.mp mem
  exact kernel! fitting_found fit r (mem_of_part there)

set_option smartUnfolding false in
/-- An inference at one of the places holds in every set that is closed under the part of the text at these places. -/
theorem holds_of_part (fit : fits k = true) {places : List Nat} (inside : ∀ i ∈ places, i < k.rules.length)
    (closed : (pageOf (withRules k (part k.rules places))).Closed B D) (C : GuardedPremises.Interpretation B) {i : Nat}
    (mem : i ∈ places) {r : Reading k} (there : (found k)[i]? = some r) : r.Holds B C D := by
  refine holds_of_closed (k := withRules k (part k.rules places)) (fits_part fit inside) closed C
    (r := Reading.within (k := k) (is := k.rules) (part k.rules places) r) ?_
  rw [found_part (accepted_of_fits fit) inside]
  exact List.mem_map_of_mem (List.mem_filterMap.mpr ⟨i, mem, there⟩)

set_option smartUnfolding false in
/-- **What a text answers belongs to every set that is closed under two parts of the text**, if each inference is in one
of them, and if the set has the laws of equality and everything that the text is told. -/
theorem member_of_parts (fit : fits k = true) {places others : List Nat} (inside : ∀ i ∈ places, i < k.rules.length)
    (inside' : ∀ i ∈ others, i < k.rules.length) (all : ∀ i < k.rules.length, i ∈ places ∨ i ∈ others)
    (first : (pageOf (withRules k (part k.rules places))).Closed B D)
    (second : (pageOf (withRules k (part k.rules others))).Closed B D)
    (laws : (equality.instances (declared k.judgments)).Holds D)
    {told : Instances (table (declared k.judgments) (claims H)) B} (known : told.Holds D)
    {C : GuardedPremises.Interpretation B} {q : Query (table (declared k.judgments) (claims H)) B}
    (answered : AnswersWith k C told q) : D q := by
  have accepted := accepted_of_fits fit
  refine answered D ((closed_iff_readings (readings_found accepted) B C D).mpr
    ⟨first.hypothesis, fun r mem => ?_⟩) ((Instances.holds_sup _ _ _).mpr ⟨equality_instances ▸ laws, known⟩)
  obtain ⟨i, there⟩ := List.mem_iff_getElem?.mp mem
  have small : i < k.rules.length := found_length accepted ▸ (List.getElem?_eq_some_iff.mp there).1
  rcases all i small with here | here
  exacts [holds_of_part fit inside first C here there, holds_of_part fit inside' second C here there]
end Parts

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift subst0)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.Dedukti (Theory Conv RuleTypingLaws)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query Facts)
open CodedDerivations
open FamilyFormation (Instances)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## The inferences about rewrite rules -/

/-- The places of the inferences that conclude a judgment without a claim. -/
def rulePlaces : List Nat := evaluated% ((List.range inferences.length).filter fun i => !places.contains i)

/-- These inferences in numbers. -/
def ruleCodes : List InferenceCode := evaluated% (part inferences rulePlaces)

theorem ruleCodes_eq : part inferences rulePlaces = ruleCodes := by kernel_reflexivity

variable {told used : Theory} {static : String → Prop} (L : RuleTypingLaws told used static) (name : Nat → String)

/-- **All inferences about rewrite rules are right.** -/
theorem rules_right : ruleCodes.Forall fun c => c.statesAll = true ∧ (model L name).Right c :=
  ⟨⟨rfl, placeVariable⟩, ⟨rfl, placeApplied⟩, ⟨rfl, rigidConstant⟩, ⟨rfl, rigidBound⟩, ⟨rfl, rigidApplication⟩,
    ⟨rfl, looseConstant⟩, ⟨rfl, looseVariable⟩, ⟨rfl, looseApplication⟩, ⟨rfl, patternConstant⟩,
    ⟨rfl, patternApplication⟩, ⟨rfl, suitsPlace⟩, ⟨rfl, suitsFunction⟩, ⟨rfl, suitsOther⟩, ⟨rfl, closesApart⟩,
    ⟨rfl, closesBoth⟩, ⟨rfl, closesLeaves⟩, ⟨rfl, closesItself⟩, ⟨rfl, leavesHas⟩, ⟨rfl, leavesGives⟩, ⟨rfl, leavesAre⟩,
    ⟨rfl, leavesWaits⟩, ⟨rfl, leavesEach⟩, ⟨rfl, splits⟩, ⟨rfl, partsNothing⟩, ⟨rfl, partsLeft⟩, ⟨rfl, partsRight⟩,
    ⟨rfl, partsPi⟩, ⟨rfl, partsLam⟩, ⟨rfl, partsApplication⟩, ⟨rfl, partsLooseLeft⟩, ⟨rfl, partsLooseRight⟩,
    ⟨rfl, partsApart⟩, ⟨rfl, knownFires⟩, ⟨rfl, knownGives⟩, ⟨rfl, knownBelow⟩, ⟨rfl, expandsHere⟩, ⟨rfl, expandsBelow⟩,
    ⟨rfl, underBoth⟩, ⟨rfl, underNext⟩, ⟨rfl, underNothing⟩, ⟨rfl, underTyped⟩, ⟨rfl, underHas⟩, ⟨rfl, underKnown⟩,
    ⟨rfl, underFires⟩, ⟨rfl, underGives⟩, ⟨rfl, underAre⟩, ⟨rfl, underWaits⟩, ⟨rfl, underEach⟩, ⟨rfl, lastWaits⟩,
    ⟨rfl, lastNothing⟩, ⟨rfl, heldNothing⟩, ⟨rfl, heldBoth⟩, ⟨rfl, keepsVariable⟩, ⟨rfl, keepsAnnotated⟩,
    ⟨rfl, keepsGuarded⟩, ⟨rfl, keepsArrow⟩⟩

/-! ## What the kernel answers -/

section
variable {V : Type} {x : V → Nat} {m : (names (V := V)).Names → Nat}

/-- **The logic and all definitions suit the values.** -/
theorem suits : (model L name).Suits formers logic meanings where
  logic r mem := by
    have there := List.mem_map_of_mem (f := codeLogic formers logic) mem
    rw [logicCodes_eq] at there
    exact List.forall_iff_forall_mem.mp logic_right _ there
  defined r mem := by
    have there := List.mem_map_of_mem (f := codeProved formers) mem
    rw [definitions_eq] at there
    exact List.forall_iff_forall_mem.mp definitions_right _ there

set_option smartUnfolding false in
/-- The logic and the definitions hold in the set of the sequents that hold. -/
theorem definitions_hold : logic.DefinitionsHold meanings (kernelLines logic (DeduktiLogicSource.Line .empty))
    ((model L name).HoldsOn kernel formers x m) :=
  (suits L name).definitionsHold (enters L name) (sorted L name) (by kernel_reflexivity) definitions_read.1 (by
    rintro _ ⟨_, line, -⟩
    cases line with
    | constant found => cases found
    | definition found => cases found
    | rule member => exact member.elim)

set_option smartUnfolding false in
/-- **What the kernel answers is so**, if everything is so that it is told. -/
theorem holds_of_answer [DecidableEq V] {given : Instances Judged (names (V := V))}
    (known : given.Holds ((model L name).HoldsOn kernel formers x m))
    {C : GuardedPremises.Interpretation (names (V := V))} {q : Query Judged (names (V := V))}
    (answered : AnswersWith kernel C given q) : (model L name).HoldsOn kernel formers x m q := by
  have hold := definitions_hold L name (x := x) (m := m)
  have inside : ∀ i ∈ rulePlaces, i < kernel.rules.length := by decide +kernel
  refine member_of_parts kernel_fits own_part.inside inside (by decide +kernel) (kernel_sound.closed hold) ?_
    ((Instances.holds_sup _ _ _).mp hold.further).1 known answered
  refine SequentValues.closed_text_of_right (k := withRules kernel (part kernel.rules rulePlaces)) (sorted L name)
    (readings_part (accepted_of_fits kernel_fits) inside) fun c mem => ?_
  rw [← found_part (accepted_of_fits kernel_fits) inside] at mem
  have there : c ∈ ruleCodes := (congrArg (c ∈ ·) ((codes_part (accepted_of_fits kernel_fits) inside formers
    inferences_eq).trans ruleCodes_eq)).mp mem
  exact List.forall_iff_forall_mem.mp (rules_right L name) c there
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues
