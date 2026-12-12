module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenGuards
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenGuards
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.CorpusSteps
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.CorpusSteps
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec
import all Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec
import all Mathlib.Data.Multiset.Defs
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.Corpus
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.Operational
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenPrograms
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PatternCodec
import all Mettapedia.GSLT.LanguageDef.DependentSignatures
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralClosedPrograms
import all Mettapedia.GSLT.Core.GSLT
import all Mettapedia.GSLT.LanguageDef.ExactEndpointCodec
import all Mettapedia.GSLT.LanguageDef.IndexedInductiveAppendSource
import all Mettapedia.GSLT.LanguageDef.InferenceChecker
import all Mettapedia.GSLT.LanguageDef.PositiveInductiveSearchTreeElaboration
import all Mettapedia.GSLT.LanguageDef.PositiveInductiveVectorTreeElaboration
import all Mettapedia.OSLF.Syntax.BindingWireBinary
import all Mettapedia.Tools.ExposedRepr
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveContextConversion
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerRawSyntax
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.PatternTelescopes
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Syntax
import all Mettapedia.TypeTheory.UniverseLevel.Algebra
/-!
# Executing the authored branch folds with fixed Transform rules

The SearchTree and VectorTree constant-result folds run in their five-variable
contexts. Each meets the same structural rule at its principal display. Raw
rows distinguish that display from the context variable to which it reduces.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralTreeFolds

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions

abbrev scalars := Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PatternCodec.binaryScalars
abbrev heads := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec.WithScalars.towerHeadCodec scalars
abbrev wire (n : Nat) := InferredRootPrograms.typedEncoding (Hosting.termEncoding heads n scalars)

section Build
variable {m n : Nat} {R : Rules Tower.Head} (D : StructuralConversionCode.RootDecoder R.computation)
variable [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)]
variable [DecidableRel R.cumulative] [DecidableRel R.headEq]

private theorem replay_of_elaborate (choices : FormationSensitiveElaboration.Choices Tower.Head D.Code)
    (fuel : Nat) (Γ : Tower.Ctx n) (t a : Tower.Tm n)
    (c : FormationSensitiveElaboration.Submission Tower.Head D.Code n)
    (ok : FormationSensitiveElaboration.elaborate R D choices fuel Γ t a = some c) :
    FormationSensitiveElaboration.replay R D Γ t a c = true := by
  cases ctx : FormationSensitiveElaboration.context R choices fuel Γ with
  | none => simp [FormationSensitiveElaboration.elaborate,ctx] at ok
  | some h =>
    cases tm : FormationSensitiveElaboration.check R choices fuel Γ t a with
    | none => simp [FormationSensitiveElaboration.elaborate,ctx,tm] at ok
    | some e =>
      by_cases checked : FormationSensitiveElaboration.replay R D Γ t a ⟨h,e⟩ = true
      · obtain rfl : ⟨h,e⟩ = c := by simpa [FormationSensitiveElaboration.elaborate,ctx,tm,checked] using ok
        exact checked
      · simp [FormationSensitiveElaboration.elaborate,ctx,tm,checked] at ok

variable (Γ : Tower.Ctx n) (s : Schema Tower.Head) (σ : Sub Tower.Head s.arity n)
variable (submissions : Fin s.arity → FormationSensitiveElaboration.Submission Tower.Head D.Code n)

/-- Prepare one actual substitution certificate from independently replayable
slot submissions. The complete ambient telescope is checked once per request. -/
def branchCertificate (i : Fin s.arity) : Receipts.Instance D [s] Γ :=
  ⟨⟨0,by simp⟩,σ,⟨(submissions i).context,fun j => (submissions j).term⟩,.refl (subst σ s.leftType)⟩

theorem certificate_checks (i : Fin s.arity)
    (valid : ∀ j, FormationSensitiveElaboration.replay R D Γ (σ j) (subst σ (Ctx.lookup s.telescope j))
      (submissions j) = true) :
    (branchCertificate D Γ s σ submissions i).arguments.check D = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨(Bool.and_eq_true_iff.mp (valid i)).1,
    List.all_eq_true.mpr fun j _ => (Bool.and_eq_true_iff.mp (valid j)).2⟩

def program (s : Schema Tower.Head) := StructuralOpenGuards.emitted heads scalars [s]

def run (c : Receipts.Instance D [s] Γ) (row : Expr) :=
  Executable.successors (StructuralOpenGuards.hooks heads scalars D [s] Γ (fun _ _ => [c])) (program s) row

/-- At an input displayed at its principal sort, the fixed rule's only possible
output is the actual reduct at that sort. -/
theorem run_iff (c : Receipts.Instance D [s] Γ) (row out : Expr) :
    out ∈ run D Γ s c row ↔ c.arguments.check D = true ∧
      (wire n).store (StructuralOpenGuards.input D [s] Γ c) = row ∧
      (wire n).store (StructuralOpenGuards.output D [s] Γ c) = out := by
  rw [run,program, StructuralOpenGuards.program_exact]
  constructor
  · rintro ⟨_,_,listed,_,ok,read,made⟩
    obtain rfl := List.mem_singleton.mp listed
    exact ⟨ok,read,made⟩
  · rintro ⟨ok,read,made⟩; exact ⟨c.index,c,.head _,rfl,ok,read,made⟩

/-- Recover the substitution from the input. The provider supplies only slot
evidence, which is independently replayed for these recovered terms. -/
def recoverWith (atSlot : Fin s.arity)
    (evidence : Fin s.arity → FormationSensitiveElaboration.Submission Tower.Head D.Code n) :
    StructuralOpenGuards.Supply D [s] Γ := fun index query => (do
  if index ≠ 0 then none else
    let (sort,subject) ← (wire n).read query
    let τ ← Matching.recover s.left subject
    if sort = subst τ s.leftType then some (branchCertificate D Γ s τ evidence atSlot) else none).toList

theorem recovered_firing (atSlot : Fin s.arity) (covers : Matching.covered s.left = true)
    (ok : (branchCertificate D Γ s σ submissions atSlot).arguments.check D = true) :
    (wire n).store (subst σ s.leftType,subst σ s.right) ∈ Executable.successors
      (StructuralOpenGuards.hooks heads scalars D [s] Γ (recoverWith D Γ s atSlot submissions)) (program s)
      ((wire n).store (subst σ s.leftType,subst σ s.left)) := by
  apply (StructuralOpenGuards.program_exact heads scalars D [s] Γ _ _ _).mpr
  refine ⟨⟨0,by simp⟩,branchCertificate D Γ s σ submissions atSlot,?_,rfl,ok,rfl,rfl⟩
  simp [recoverWith,(wire n).read_store,Matching.recover_instance s.left covers σ]

/-- If the source exposes every slot, every possible receipt that matches it
has the same substitution. Thus any other syntactic display is excluded
even if one offers a different receipt or changes the search strategy. -/
theorem other_display (covers : Matching.covered s.left = true) (other : Tower.Tm n)
    (different : subst σ s.leftType ≠ other) (offers : StructuralOpenGuards.Supply D [s] Γ) (out : Expr) :
    out ∉ Executable.successors (StructuralOpenGuards.hooks heads scalars D [s] Γ offers) (program s)
      ((wire n).store (other,subst σ s.left)) := by
  intro hit
  obtain ⟨_,c,_,_,_,src,_⟩ := (StructuralOpenGuards.program_exact heads scalars D [s] Γ offers _ _).mp hit
  obtain ⟨i,τ,args,cv⟩ := c
  have index : i = ⟨0,by simp⟩ := Fin.ext (by have bound := i.isLt; change i.val < 1 at bound; change i.val = 0; omega)
  subst i
  obtain ⟨sortEq,termEq⟩ := Prod.mk.inj ((wire n).injective src)
  change subst τ s.leftType = other at sortEq
  change subst τ s.left = subst σ s.left at termEq
  exact different ((Matching.unique_assignment s.left covers termEq) ▸ sortEq)

end Build


namespace SearchTree
open PositiveInductiveSearchTreeGuest PositiveInductiveSearchTreeElaboration.Branch

abbrev row := CorpusSteps.SearchTree.foldBranch

local instance : DecidableRel inventoryRules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred inventoryRules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (inventoryRules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel inventoryRules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel inventoryRules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

/-- Compute the five actual elaboration submissions of the constant-result
SearchTree fold using its existing declaration environment and choices. -/
def submission (j : Fin 5) : FormationSensitiveElaboration.Submission Tower.Head inventoryDecoder.Code 5 :=
  (FormationSensitiveElaboration.elaborate inventoryRules inventoryDecoder inventoryChoices 512 context
    (assignment j) (subst assignment (Ctx.lookup branchContext j))).get (slots j)

theorem submission_replays (j : Fin 5) : FormationSensitiveElaboration.replay inventoryRules inventoryDecoder context
    (assignment j) (subst assignment (Ctx.lookup branchContext j)) (submission j) = true :=
  replay_of_elaborate (R := inventoryRules) inventoryDecoder inventoryChoices 512 context _ _ _ (Option.some_get _).symm


abbrev principal : Tower.Tm 5 := subst assignment row.leftType
abbrev source : Tower.Tm 5 := subst assignment row.left
abbrev target : Tower.Tm 5 := subst assignment row.right
abbrev start := (wire 5).store (principal,source)
abbrev finish := (wire 5).store (principal,target)

def cert : Receipts.Instance (R := inventoryRules) inventoryDecoder [row] context :=
  branchCertificate (R := inventoryRules) inventoryDecoder context row assignment submission (0 : Fin 5)

theorem checked_certificate : cert.arguments.check (R := inventoryRules) inventoryDecoder = true :=
  certificate_checks (R := inventoryRules) inventoryDecoder context row assignment submission _ submission_replays

def successors (rowValue : Expr) := run (R := inventoryRules) inventoryDecoder context row cert rowValue

theorem successor_iff (out : Expr) : out ∈ successors start ↔ out = finish := by
  refine (run_iff (R := inventoryRules) inventoryDecoder context row cert start out).trans ?_
  constructor
  · rintro ⟨_,_,made⟩; exact made.symm
  · rintro rfl; exact ⟨checked_certificate,rfl,rfl⟩

theorem principal_fires : finish ∈ successors start := (successor_iff _).mpr rfl

theorem other_display_refused (offers : StructuralOpenGuards.Supply inventoryDecoder [row] context) (out : Expr) :
    out ∉ Executable.successors (StructuralOpenGuards.hooks (R := inventoryRules) heads scalars inventoryDecoder [row] context offers)
      (program row) ((wire 5).store ((.var 3 : Tower.Tm 5),source)) :=
  other_display (R := inventoryRules) inventoryDecoder context row assignment (by decide +kernel) (.var 3) (fun eq => by cases eq) offers out

open PositiveInductiveSearchTreeElaboration in
/-- The fold function obtained by compiling the source module reaches this
very source of the structural firing in the guest semantics. -/
theorem authored_application :
    ∃ f, proposedFunction = some f ∧
      Reduces (TypedEquality.Normalization.appSpine (liftClosed f)
        [.var 4,.var 3,.var 2,.var 1,branchApp (.var 4) (.var 0)]) source ∧
      finish ∈ successors start := by
  exact ⟨_,function_emitted,source_application _ function_emitted _ _ _ _ _,principal_fires⟩


/-- Compute the substitution from the actual subject before proposing evidence. -/
def discovered (fuel : Nat) (query : Expr) :=
  Executable.successors (StructuralOpenGuards.hooks (R := inventoryRules) heads scalars inventoryDecoder [row] context
    (StructuralOpenGuards.discover (R := inventoryRules) heads scalars inventoryDecoder [row] context inventoryChoices fuel))
    (program row) query

def recovered (query : Expr) :=
  Executable.successors (StructuralOpenGuards.hooks (R := inventoryRules) heads scalars inventoryDecoder [row] context
    (recoverWith (R := inventoryRules) inventoryDecoder context row (0 : Fin 5) submission)) (program row) query

theorem recovered_branch : finish ∈ recovered start :=
  recovered_firing (R := inventoryRules) inventoryDecoder context row assignment submission (0 : Fin 5)
    (by decide +kernel) checked_certificate

theorem principal_and_converted :
    finish ∈ successors start ∧ Conv inventoryRules.headEq principal (.var 3) inventoryRules.computation ∧
    InstanceAt inventoryRules {row} context (.var 3) source target :=
  ⟨principal_fires,result_conversion,CorpusSteps.SearchTree.branch_instance⟩

end SearchTree

namespace VectorTree
open PositiveInductiveVectorTreeGuest ResultFold

abbrev row := CorpusSteps.VectorTree.foldBranch

local instance : DecidableRel checkingRules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred checkingRules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (checkingRules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel checkingRules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel checkingRules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))


abbrev principal : Tower.Tm 5 := subst assignment row.leftType
abbrev source : Tower.Tm 5 := subst assignment row.left
abbrev target : Tower.Tm 5 := subst assignment row.right
abbrev start := (wire 5).store (principal,source)
abbrev finish := (wire 5).store (principal,target)

def cert : Receipts.Instance (R := checkingRules) checkingDecoder [row] context :=
  branchCertificate (R := checkingRules) checkingDecoder context row assignment slotSubmission (0 : Fin 5)

theorem checked_certificate : cert.arguments.check (R := checkingRules) checkingDecoder = true :=
  certificate_checks (R := checkingRules) checkingDecoder context row assignment slotSubmission _ slots_checked

def successors (rowValue : Expr) := run (R := checkingRules) checkingDecoder context row cert rowValue

theorem successor_iff (out : Expr) : out ∈ successors start ↔ out = finish := by
  refine (run_iff (R := checkingRules) checkingDecoder context row cert start out).trans ?_
  constructor
  · rintro ⟨_,_,made⟩; exact made.symm
  · rintro rfl; exact ⟨checked_certificate,rfl,rfl⟩

theorem principal_fires : finish ∈ successors start := (successor_iff _).mpr rfl

theorem other_display_refused (offers : StructuralOpenGuards.Supply checkingDecoder [row] context) (out : Expr) :
    out ∉ Executable.successors (StructuralOpenGuards.hooks (R := checkingRules) heads scalars checkingDecoder [row] context offers)
      (program row) ((wire 5).store ((.var 4 : Tower.Tm 5),source)) :=
  other_display (R := checkingRules) checkingDecoder context row assignment (by decide +kernel) (.var 4) (fun eq => by cases eq) offers out

/-- The computed contractum of the actual parsed branch reduces by beta
to the result-algebra application in the source order. -/
theorem parsed_application : finish ∈ successors start ∧
    TypedEquality.Reduces checkingRules target projectedTarget :=
  ⟨principal_fires,parsed_branch_beta checkingRules⟩

/-- Substitute zero for the arity while retaining the same open vector of
children, whose length is the independent context variable. Reuse the correct
certificates for all five slots, without trusting what those copies claim. -/
def wrongLength : Sub Tower.Head 5 5 := fun j =>
  if j.val = 1 then NativeNaturalVectorFamilies.zeroTm else assignment j

def forged : Receipts.Instance (R := checkingRules) checkingDecoder [row] context :=
  branchCertificate (R := checkingRules) checkingDecoder context row wrongLength slotSubmission (0 : Fin 5)

private theorem children_refused :
    StructuralTypingReplay.check checkingRules (FormationSensitiveChecking.conversionCheck (R := checkingRules) checkingDecoder)
      context (wrongLength 0) (subst wrongLength (Ctx.lookup branchContext 0)) (slotSubmission 0).term = false := by
  decide +kernel

theorem forged_refused : forged.arguments.check (R := checkingRules) checkingDecoder = false := by
  cases ok : forged.arguments.check (R := checkingRules) checkingDecoder with
  | false => rfl
  | true =>
    have all := (Bool.and_eq_true_iff.mp ok).2
    have child := (List.all_eq_true.mp all) (0 : Fin 5) (List.mem_finRange _)
    exact (Bool.noConfusion (children_refused.symm.trans child))

theorem forged_suppresses_rule (rowValue : Expr) : run (R := checkingRules) checkingDecoder context row forged rowValue = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro out hit
  have valid := ((run_iff (R := checkingRules) checkingDecoder context row forged rowValue out).mp hit).1
  exact Bool.noConfusion (forged_refused.symm.trans valid)


/-- Compute the substitution from the actual subject before proposing evidence. -/
def discovered (fuel : Nat) (query : Expr) :=
  Executable.successors (StructuralOpenGuards.hooks (R := checkingRules) heads scalars checkingDecoder [row] context
    (StructuralOpenGuards.discover (R := checkingRules) heads scalars checkingDecoder [row] context declarationChoices fuel))
    (program row) query

def recovered (query : Expr) :=
  Executable.successors (StructuralOpenGuards.hooks (R := checkingRules) heads scalars checkingDecoder [row] context
    (recoverWith (R := checkingRules) checkingDecoder context row (0 : Fin 5) slotSubmission)) (program row) query

theorem recovered_branch : finish ∈ recovered start :=
  recovered_firing (R := checkingRules) checkingDecoder context row assignment slotSubmission (0 : Fin 5)
    (by decide +kernel) checked_certificate

theorem principal_and_converted :
    finish ∈ successors start ∧ Conv checkingRules.headEq principal (.var 4) checkingRules.computation ∧
    InstanceAt checkingRules {row} context (.var 4) source target :=
  ⟨principal_fires,result_conversion,CorpusSteps.VectorTree.branch_instance⟩

end VectorTree

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralTreeFolds
