module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.ConvertedConstructorPlaces
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativeNaturalVectorConversion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Annotated.DeclarationRewriting
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

/-! # Rewriting the length of a vector constructor

The authored AddZero row steps forward. Its interpreted natural recursor
also has a selected zero computation rule, which supplies the separate
conversion used to keep the original displayed vector length.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.ConvertedConstructorPlaces.NatVec
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open NativeNaturalVectorFamilies
open Programs.ComputationProfiles (naturalOnly)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions

abbrev selected := Programs.ComputationProfiles.rules naturalOnly
abbrev decoder := Programs.ComputationProfiles.decoder naturalOnly
abbrev opaqueSelection : Programs.ComputationProfiles.Selection := fun _ => false
abbrev opaqueRules := Programs.ComputationProfiles.rules opaqueSelection

local instance (enabled : Programs.ComputationProfiles.Selection) : DecidableRel (Programs.ComputationProfiles.rules enabled).headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance (enabled : Programs.ComputationProfiles.Selection) : DecidablePred (Programs.ComputationProfiles.rules enabled).isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance (enabled : Programs.ComputationProfiles.Selection) : ∀ u v w, Decidable ((Programs.ComputationProfiles.rules enabled).join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance (enabled : Programs.ComputationProfiles.Selection) : DecidableRel (Programs.ComputationProfiles.rules enabled).cumulative :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.cumulative h u))
local instance (enabled : Programs.ComputationProfiles.Selection) : DecidableRel (Programs.ComputationProfiles.rules enabled).headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

abbrev context : Tower.Ctx 4 := .snoc (.snoc (.snoc (.snoc .nil (sortTm elementLevel)) natTm) (.var 1))
  (vecApp (.var 2) (.var 1))
abbrev carrier : Tower.Tm 4 := .var 3
abbrev lengthTerm : Tower.Tm 4 := .var 2
abbrev element : Tower.Tm 4 := .var 1
abbrev tailTerm : Tower.Tm 4 := .var 0

def requested := Site.ofRequest AuthoredConstructorPlaces.NatVec.readHeader
  ⟨"Cons","n",[carrier,Programs.add zeroTm lengthTerm,element,tailTerm]⟩

theorem malformed_request :
    (Site.ofRequest AuthoredConstructorPlaces.NatVec.readHeader
      ⟨"Cons","absent",[carrier,Programs.add zeroTm lengthTerm,element,tailTerm]⟩).isNone = true ∧
    (Site.ofRequest AuthoredConstructorPlaces.NatVec.readHeader
      ⟨"Cons","n",[carrier,Programs.add zeroTm lengthTerm,element]⟩).isNone = true := by decide +kernel

def occurrence : Site Tower.Head 4 := requested.get (by decide +kernel)

abbrev source := vconsApp carrier (Programs.add zeroTm lengthTerm) element tailTerm
abbrev target := vconsApp carrier lengthTerm element tailTerm
abbrev display := vecApp carrier (succApp (Programs.add zeroTm lengthTerm))
abbrev newPrincipal := vecApp carrier (succApp lengthTerm)
abbrev cv : ConversionChoices (n := 4) decoder := Programs.choices.conversion 48
abbrev heads := FairNativeProfiles.heads
abbrev scalars := PatternCodec.binaryScalars
abbrev wire := StructuralConvertedPrograms.wire (n := 4) heads scalars
abbrev rows := [CorpusSteps.Append.addZero]

theorem authored : CorpusSteps.Append.readRow "AddZero" ["m"] = some (Programs.add zeroTm (.var 0),.var 0) :=
  CorpusSteps.Append.source_rows.1

theorem interpretation {n : Nat} (m : Tower.Tm n) :
    Conv selected.headEq (Programs.add zeroTm m) m selected.computation :=
  Programs.ComputationProfiles.NaturalConversion.addition_zero m

theorem controls : occurrence.term = source ∧ occurrence.replace lengthTerm = target ∧ occurrence.result = display ∧
    display ≠ newPrincipal ∧ qualify decoder Programs.choices 96 context occurrence (.sort elementLevel) = true ∧
    accept decoder Programs.choices 96 context occurrence cv lengthTerm = true := by decide +kernel

theorem typed : FormationSensitive.Judgment selected context source display ∧
    FormationSensitive.Judgment selected context target display := by
  change FormationSensitive.Judgment selected context occurrence.term occurrence.result ∧
    FormationSensitive.Judgment selected context (occurrence.replace lengthTerm) occurrence.result
  exact accepted_preserves decoder Programs.choices 96 context occurrence controls.2.2.2.2.1 cv controls.2.2.2.2.2

def pool := (Hosting.propose decoder rows (Γ := context) natTm Programs.choices 96 ⟨0,by decide⟩
  (fun _ => lengthTerm)).toList

def child := PlacedTransform.rootMachine heads scalars decoder context [] rows [] pool

def machine := wrap decoder Programs.choices 96 context occurrence heads scalars (.sort elementLevel) cv child

theorem installed : FramedTransform.Cross machine (wire.store (display,source)) (wire.store (display,target)) := by
  apply (wrap_iff decoder Programs.choices 96 context occurrence heads scalars _ cv child _).mpr
  refine ⟨controls.2.2.2.2.1,lengthTerm,?_,controls.2.2.2.2.2,rfl⟩
  apply (PlacedTransform.root_machine_iff heads scalars decoder context [] rows [] pool _ _ _).mpr
  decide +kernel

def endFrames :=
  let advance := Executable.successors machine.hooks machine.rows
  ((advance (StructuralPhaseRules.frame false (wire.store (display,source)))).flatMap advance).flatMap advance

theorem distinct_lengths {k : Nat} :
    ¬ Conv selected.headEq (zeroTm : Tower.Tm k) (succApp zeroTm) selected.computation := by
  open ConstructorSystem Programs.ComputationProfiles.NaturalConversion in
    intro cv
    have zero : Normal selected (zeroTm : Tower.Tm k) := constant_normal zeroName
    have succ : Normal selected (succApp (zeroTm : Tower.Tm k)) :=
      Normal.app (constant_normal succName) zero (fun _ h => by cases h) (by
        intro t root
        have shape := root_head root
        change some (succName,1) = some (natEliminateName,4) at shape
        exact (by decide : (1 : Nat) ≠ 4) (congrArg Prod.snd (Option.some.inj shape)))
    obtain ⟨v,l,r⟩ := churchRosser cv
    have clash := (zero.stepStar l).symm.trans (succ.stepStar r)
    cases clash

theorem wrong_index_rejected {k : Nat} (code : StructuralConversionCode.Code Tower.Head decoder.Code k) :
    code.check selected.headEq decoder.decode zeroTm (succApp zeroTm) = false :=
  Bool.eq_false_iff.mpr fun accepted => distinct_lengths (StructuralConversionCode.Code.check_sound decoder accepted)

open ConstructorSystem
private theorem no_opaque_root {k : Nat} {x y : Tower.Tm k} (root : opaqueRules.computation.step x y) : False := by
  cases (Programs.Annotated.presentation opaqueSelection).mp root with
  | instantiate h _ =>
    obtain ⟨_,disabled,_⟩ := h
    cases disabled

private theorem pure_var {k : Nat} (i : Fin k) : Normal Tower.rules (.var i) := by
  intro t st
  cases st with
  | root h => cases h

private theorem pure_lam {k : Nat} {b : Tower.Tm (k+1)} (normal : Normal Tower.rules b) :
    Normal Tower.rules (.lam b) := by
  intro t st
  cases st with
  | root h => cases h
  | congLam h => exact normal h

private theorem pure_app {k : Nat} {f a : Tower.Tm k} (fn : Normal Tower.rules f) (arg : Normal Tower.rules a)
    (neutral : ∀ b, f ≠ .lam b) : Normal Tower.rules (.app f a) :=
  Normal.app fn arg neutral (by intro _ h; cases h)

/-- With all declaration computations withheld, beta and projections still
act. Both endpoints below are distinct normal forms even in that theory. -/
theorem opaque_separates {k : Nat} (i : Fin k) :
    ¬ Conv opaqueRules.headEq (Programs.add zeroTm (.var i)) (.var i) opaqueRules.computation := by
  intro cv
  have pure : Conv Tower.rules.headEq (Programs.add zeroTm (.var i)) (.var i) Tower.rules.computation :=
    Relation.EqvGen.mono (fun _ _ st => StepCore.root_mono (fun root => (no_opaque_root root).elim) st) _ _ cv
  have cn {q : Nat} (name : Lean.Name) : Normal Tower.rules (.const name : Tower.Tm q) :=
    Normal.const name (by intro _ h; cases h)
  have old : Normal Tower.rules (Programs.add zeroTm (.var i)) := by
    unfold Programs.add natEliminateApp succApp zeroTm natTm
    repeat first | apply pure_app | apply pure_lam | exact cn _ | exact pure_var _ | (intro b h; cases h)
  obtain ⟨v,l,r⟩ := LevelTower.churchRosser pure
  have clash := (old.stepStar l).symm.trans (Normal.stepStar (pure_var i) r)
  cases clash

theorem opaque_qualified : CorpusSteps.Append.addZero.Qualified opaqueRules := by
  let D := Programs.ComputationProfiles.decoder opaqueSelection
  exact ⟨checks_sound D Programs.choices 96 (by decide +kernel),
    checks_sound D Programs.choices 96 (by decide +kernel),.refl _⟩

/-- The directed source citation still checks with declaration computation
disabled. Its status as a rewrite alone cannot supply the conversion. -/
theorem opaque_root_fires :
    InstanceAt opaqueRules {e | e ∈ rows} context natTm (Programs.add zeroTm lengthTerm) lengthTerm := by
  let D := Programs.ComputationProfiles.decoder opaqueSelection
  let x := FormationSensitiveElaboration.elaborate opaqueRules D Programs.choices 96 context lengthTerm natTm
  have someX : x.isSome = true := by decide +kernel
  obtain ⟨c,checked⟩ := Option.isSome_iff_exists.mp someX
  have formed := (FormationSensitiveElaboration.elaborate_sound opaqueRules D Programs.choices 96 _ _ _ c checked).context
  apply (Receipts.instance_iff D rows formed _ _ _).mpr
  let found := Hosting.propose D rows (Γ := context) natTm Programs.choices 96 ⟨0,by decide⟩ (fun _ => lengthTerm)
  let receipt := found.get (by decide +kernel)
  exact ⟨receipt,by decide +kernel⟩

def zeroOccurrence : Site Tower.Head 0 :=
  (Site.ofRequest AuthoredConstructorPlaces.NatVec.readHeader
    ⟨"Cons","n",[natTm,zeroTm,zeroTm,vnilApp natTm]⟩).get (by decide +kernel)

/-- Even changing the child runner cannot make the invalid length appear
in a completed return. The existing tail and caller display stay fixed. -/
theorem zero_cannot_return_succ (cv : ConversionChoices (n := 0) decoder) (child : FramedTransform.Machine) :
    ¬ FramedTransform.Cross (wrap decoder Programs.choices 96 .nil zeroOccurrence heads scalars (.sort elementLevel) cv child)
      ((StructuralConvertedPrograms.wire heads scalars).store (zeroOccurrence.result,zeroOccurrence.term))
      ((StructuralConvertedPrograms.wire heads scalars).store (zeroOccurrence.result,zeroOccurrence.replace (succApp zeroTm))) :=
  forbidden_return decoder Programs.choices 96 .nil zeroOccurrence heads scalars _ cv child _ distinct_lengths

/-- All completed crossings have this single answer at the original
display. The execution may be inspected separately, firing by firing. -/
theorem only_answer (t : Tower.Tm 4) :
    FramedTransform.Cross machine (wire.store (display,source)) (wire.store (display,t)) ↔ t = target := by
  constructor
  · intro crossed
    obtain ⟨_,r,inside,_,atTarget⟩ := (wrap_iff decoder Programs.choices 96 context occurrence heads scalars _ cv child t).mp crossed
    have hit := (PlacedTransform.root_machine_iff heads scalars decoder context [] rows [] pool _ _ _).mp inside
    have singleton : StructuralPhaseSearch.stepSet decoder [] rows context occurrence.domain [] pool occurrence.old =
        {lengthTerm} := by decide +kernel
    rw [singleton,Finset.mem_singleton] at hit
    subst r
    exact atTarget.symm
  · rintro rfl; exact installed

/-- The source AddZero rule remains available at Nat, while the same vector
update is impossible through this policy without natural iota. -/
theorem opaque_cannot_return (cv : ConversionChoices (n := 4) (Programs.ComputationProfiles.decoder opaqueSelection))
    (child : FramedTransform.Machine) :
    ¬ FramedTransform.Cross (wrap (Programs.ComputationProfiles.decoder opaqueSelection) Programs.choices 96
      context occurrence heads scalars (.sort elementLevel) cv child) (wire.store (display,source)) (wire.store (display,target)) :=
  forbidden_return (Programs.ComputationProfiles.decoder opaqueSelection) Programs.choices 96 context occurrence heads scalars
    _ cv child lengthTerm (opaque_separates _)

end Mettapedia.GSLT.LanguageDef.DependentSignatures.ConvertedConstructorPlaces.NatVec
