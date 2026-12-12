module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralConvertedFolds
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralFoldCaseTransport
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.ConvertedConstructorPlaces
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

/-! # Both authored tree-fold cases in one structural Transform program

In each tree the leaf reduces directly to application of the chosen method
to its answer. Fold is interpreted by the same checked constant-result fold
used for the branch. Both schemas are installed in the source order and
share one context and one finite evidence pool. The branch probe uses empty
children, which remain well-typed in the context of the leaf's answer.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralFoldCases
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions
open StructuralTreeFolds (heads scalars wire)
open IndexedInductive.OperationSource (Symbol selectModule findName lower)

def readSolved (source : ModuleSource.Module) (symbols : List (Symbol Tower.Head)) (names : List String) :
    Option (Tower.Tm names.length × Tower.Tm names.length) := do
  let selected ← selectModule source
  let [row] := selected.rules.filter (fun r => r.name == "FoldSolved") | none
  guard (row.typeContext.isEmpty && row.premises.isEmpty && row.bindings.isNone)
  let env := fun x => (findName names x).map Tm.var
  return (← lower symbols env 32 row.left, ← lower symbols env 32 row.right)

section Program
variable {n : Nat} {R : Rules Tower.Head} (D : StructuralConversionCode.RootDecoder R.computation)
variable [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)]
variable [DecidableRel R.cumulative] [DecidableRel R.headEq]
variable (Γ : Tower.Ctx n) (rows : List (Schema Tower.Head))

structure Probe (rows : List (Schema Tower.Head)) (n : Nat) where
  rule : Fin rows.length
  arguments : Sub Tower.Head rows[rule].arity n
  display : Tower.Tm n

namespace Probe
variable {rows}
abbrev source (q : Probe rows n) := subst q.arguments rows[q.rule].left
abbrev target (q : Probe rows n) := subst q.arguments rows[q.rule].right
end Probe

variable (choices : FormationSensitiveElaboration.Choices Tower.Head D.Code) (fuel : Nat)
def certificate (q : Probe rows n) :=
  Hosting.propose (R := R) D rows (Γ := Γ) q.display choices fuel q.rule q.arguments

variable (provide : Probe rows n → Option (Receipts.Instance D rows Γ))
def checked (q : Probe rows n) : Bool :=
  (provide q).any fun c =>
    decide (c.index = q.rule) && decide (c.endpoints D q.display = some (q.source,q.target))

def supply (qs : List (Probe rows n)) : StructuralOpenGuards.Supply D rows Γ := fun _ _ =>
  qs.filterMap provide

def run (qs : List (Probe rows n)) :=
  Executable.successors (StructuralConvertedPrograms.hooks heads scalars D rows Γ (supply D Γ rows provide qs))
    (StructuralConvertedPrograms.emitted heads scalars rows)

private theorem selected {q : Probe rows n} (ok : checked D Γ rows provide q = true) :
    ∃ c, provide q = some c ∧ c.index = q.rule ∧
      c.endpoints D q.display = some (q.source,q.target) := by
  obtain ⟨c,provided,yes⟩ := (Option.any_eq_true _ _).mp ok
  exact ⟨c,provided,of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1,of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2⟩

theorem checked_source (formed : FormationSensitive.ContextFormation R Γ) {q : Probe rows n}
    (ok : checked D Γ rows provide q = true) :
    InstanceAt R {r | r ∈ rows} Γ q.display q.source q.target := by
  obtain ⟨c,_,_,seen⟩ := selected D Γ rows provide ok
  exact (Receipts.instance_iff D rows formed _ _ _).mpr ⟨c,seen⟩

theorem checked_fires (qs : List (Probe rows n)) (q : Probe rows n) (included : q ∈ qs)
    (ok : checked D Γ rows provide q = true) :
    (wire n).store (q.display,q.target) ∈ run D Γ rows provide qs ((wire n).store (q.display,q.source)) := by
  obtain ⟨c,found,atRule,ends⟩ := selected D Γ rows provide ok
  apply (StructuralConvertedPrograms.program_exact heads scalars D rows Γ (supply D Γ rows provide qs) _ _ _).mpr
  exact ⟨q.rule,c,List.mem_filterMap.mpr ⟨q,included,found⟩,atRule,_,ends,rfl⟩

/-- The fixed evidence pool cannot emit from a different source, even
when its term has the same outer constructor as a successful query. -/
theorem missing_source (qs : List (Probe rows n)) (valid : qs.all (checked D Γ rows provide) = true)
    (a x : Tower.Tm n) (absent : ∀ q ∈ qs, q.source ≠ x) (out : NamesOnTheStep.Expr) :
    out ∉ run D Γ rows provide qs ((wire n).store (a,x)) := by
  intro fired
  obtain ⟨_,c,offered,_,t,ends,_⟩ := (StructuralConvertedPrograms.program_exact heads scalars D rows Γ
    (supply D Γ rows provide qs) a x out).mp fired
  obtain ⟨q,member,made⟩ := List.mem_filterMap.mp offered
  obtain ⟨other,known,_,good⟩ := selected D Γ rows provide (List.all_eq_true.mp valid q member)
  have same := Option.some.inj (known.symm.trans made)
  subst other
  have src := ((StructuralConvertedPrograms.endpoints_iff D rows Γ _ _ _ c).mp good).2.1
  have wrong := ((StructuralConvertedPrograms.endpoints_iff D rows Γ _ _ _ c).mp ends).2.1
  exact absent q member (src.symm.trans wrong)

end Program

namespace SearchTree
open PositiveInductiveSearchTreeGuest PositiveInductiveSearchTreeElaboration
local instance : DecidableRel inventoryRules.headTyping := fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred inventoryRules.isUniverse := fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (inventoryRules.join u v w) := fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel inventoryRules.cumulative := fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel inventoryRules.headEq := fun u v => inferInstanceAs (Decidable (Tower.rules.headEq u v))

abbrev context : Tower.Ctx 5 := .snoc Branch.contextABFN (.var 3)
abbrev child : Tower.Tm 5 := solvedApp (.var 4) (.var 0)
abbrev source := fold (.var 4) (.var 3) (.var 2) (.var 1) child
abbrev target : Tower.Tm 5 := .app (.var 2) (.var 0)
abbrev display : Tower.Tm 5 := .var 3
abbrev principal : Tower.Tm 5 := .app (constantMotive display) child

def symbols : List (Symbol Tower.Head) := [
  ⟨"Fold",5,fold (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)⟩, ⟨"solved",2,solvedApp (.var 1) (.var 0)⟩, ⟨"Apply",2,.app (.var 1) (.var 0)⟩]

theorem source_read : readSolved Corpus.SearchTree.source symbols ["answer","node","leaf","B","A"] = some (source,target) := by decide +kernel

def solved : Schema Tower.Head := ⟨5,context,source,target,principal,display⟩

theorem solved_qualified : solved.Qualified inventoryRules := by
  refine ⟨ConvertedConstructorPlaces.checks_sound (R := inventoryRules) inventoryDecoder inventoryChoices 192 (by decide +kernel),
    ConvertedConstructorPlaces.checks_sound (R := inventoryRules) inventoryDecoder inventoryChoices 192 (by decide +kernel),?_⟩
  exact (Relation.EqvGen.rel _ _ (StepCore.betaPi (.var 4) child)).symm

/-- The direct source clause performs the guest's solved computation and
then applies the generated leaf adapter by beta. -/
theorem guest_reduction : TypedEquality.Reduces PositiveInductiveSearchTreeGuest.rules source target := by
  let method : Tower.Tm 5 := solvedMethod (.var 2)
  have iota : StepCore PositiveInductiveSearchTreeGuest.rules.computation PositiveInductiveSearchTreeGuest.rules.headEq
      source (.app method (.var 0)) :=
    .root (.declared ⟨IotaEvidence.solved _ _ _ _ _⟩)
  exact Relation.ReflTransGen.head iota (.single (.betaPi _ _))

theorem compiled_fold_enters :
    ∃ f, proposedFunction = some f ∧ Reduces (TypedEquality.Normalization.appSpine (liftClosed f)
      [.var 4,.var 3,.var 2,.var 1,child]) source :=
  ⟨_,function_emitted,source_application _ function_emitted _ _ _ _ _⟩

abbrev branch := CorpusSteps.SearchTree.foldBranch
def rows := [solved,branch]

theorem source_order : (selectModule Corpus.SearchTree.source).map (fun m => m.rules.map (·.name)) =
    some ["FoldSolved","FoldBranch"] := by decide +kernel

theorem two_rules : (StructuralConvertedPrograms.emitted heads scalars rows).length = 2 := by
  simp [StructuralConvertedPrograms.emitted,rows]

theorem both_qualified : ∀ row ∈ rows, row.Qualified inventoryRules := by
  intro row mem
  rcases List.mem_cons.mp mem with rfl | other
  · exact solved_qualified
  · obtain rfl := List.mem_singleton.mp other
    exact CorpusSteps.SearchTree.qualified

def branchArgs : Sub Tower.Head 5 5 := Function.update Branch.assignment 0 (NativeIndexedFamilies.Intrinsic.nilApp (treeApp (.var 4)))

def probes : List (Probe rows 5) :=
  [⟨⟨0,by decide⟩,ids,principal⟩, ⟨⟨0,by decide⟩,ids,display⟩, ⟨⟨1,by decide⟩,branchArgs,subst branchArgs branch.leftType⟩, ⟨⟨1,by decide⟩,branchArgs,display⟩]

abbrev offer := certificate (R := inventoryRules) inventoryDecoder context rows inventoryChoices 192
def query := run (R := inventoryRules) inventoryDecoder context rows offer probes

theorem accepted : probes.all (checked (R := inventoryRules) inventoryDecoder context rows offer) = true := by decide +kernel

theorem source_and_transform (q : Probe rows 5) (used : q ∈ probes) :
    InstanceAt inventoryRules {r | r ∈ rows} context q.display q.source q.target ∧
    (wire 5).store (q.display,q.target) ∈ query ((wire 5).store (q.display,q.source)) := by
  have yes := List.all_eq_true.mp accepted q used
  exact ⟨checked_source (R := inventoryRules) inventoryDecoder context rows offer solved_qualified.left.context yes,
    checked_fires (R := inventoryRules) inventoryDecoder context rows offer probes q used yes⟩

def exactAnswers := probes.map fun q => query ((wire 5).store (q.display,q.source)) == [(wire 5).store (q.display,q.target)]

abbrev wrongSource : Tower.Tm 5 := fold (.var 4) (.var 3) (.var 2) (.var 1) (solvedApp (.var 4) (.var 4))

/-- The leaf argument here is a type in the position requiring an element of A. -/
theorem wrong_answer (out : NamesOnTheStep.Expr) : out ∉ query ((wire 5).store (display,wrongSource)) := by
  apply missing_source (R := inventoryRules) inventoryDecoder context rows offer probes accepted
  have absent : probes.all (fun q => decide (q.source ≠ wrongSource)) = true := by decide +kernel
  exact fun q h => of_decide_eq_true (List.all_eq_true.mp absent q h)

end SearchTree

namespace VectorTree
open PositiveInductiveVectorTreeGuest ResultFold
local instance : DecidableRel checkingRules.headTyping := fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred checkingRules.isUniverse := fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (checkingRules.join u v w) := fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel checkingRules.cumulative := fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel checkingRules.headEq := fun u v => inferInstanceAs (Decidable (Tower.rules.headEq u v))

abbrev context : Tower.Ctx 4 := .snoc contextRSB answerTm
abbrev child : Tower.Tm 4 := solvedApp (.var 0)
abbrev source := fold (.var 3) (.var 2) (.var 1) child
abbrev target : Tower.Tm 4 := .app (.var 2) (.var 0)
abbrev display : Tower.Tm 4 := .var 3
abbrev principal : Tower.Tm 4 := .app (NativeVectorAll.ResultView.predicate display) child

def symbols : List (Symbol Tower.Head) := [
  ⟨"Fold",4,fold (.var 3) (.var 2) (.var 1) (.var 0)⟩, ⟨"solved",1,solvedApp (.var 0)⟩, ⟨"Apply",2,.app (.var 1) (.var 0)⟩]

theorem source_read : readSolved Corpus.VectorTree.source symbols ["answer","B","S","P"] = some (source,target) := by decide +kernel

def solved : Schema Tower.Head := ⟨4,context,source,target,principal,display⟩

/-- Reuse the existing checked branch adapter in the four-variable caller.
Its original length and child-vector parameters are instantiated by zero
and the empty vector. Both fields form a checked substitution. -/
def emptyChildren : Sub Tower.Head 5 4 :=
  consSub (NativeNaturalVectorFamilies.vnilApp treeTm) (consSub NativeNaturalVectorFamilies.zeroTm (renSub wk))

private theorem emptyChildren_typed : FormationSensitive.CtxMor checkingRules ResultFold.context context emptyChildren := by
  intro j
  fin_cases j <;> exact (ConvertedConstructorPlaces.checks_sound (R := checkingRules) checkingDecoder declarationChoices
    128 (by decide +kernel)).typing

private def methods : Sub Tower.Head 3 4 := fun i => subst emptyChildren (ResultFold.assignment i.succ.succ)

private theorem methods_typed : FormationSensitive.CtxMor checkingRules contextPZB context methods := by
  intro j
  have orig := (FormationSensitive.CtxMor.dropNewest (FormationSensitive.CtxMor.dropNewest ResultFold.contextMorphism)) j
  have transported := orig.substitute emptyChildren_typed
  change FormationSensitive.Typing checkingRules context (subst emptyChildren (ResultFold.assignment j.succ.succ))
    (subst (fun i : Fin 3 => subst emptyChildren (ResultFold.assignment i.succ.succ)) (Ctx.lookup contextPZB j))
  exact (subst_comp emptyChildren (fun i : Fin 3 => ResultFold.assignment i.succ.succ)
    (Ctx.lookup contextPZB j)) ▸ transported

private def solvedArgs : Sub Tower.Head 4 4 := consSub (.var 0) methods

private theorem solvedArgs_typed : FormationSensitive.CtxMor checkingRules solvedContext context solvedArgs :=
  methods_typed.extend (show FormationSensitive.Typing checkingRules context (.var 0) answerTm from .var 0)

theorem solved_qualified : solved.Qualified checkingRules := by
  have lhs := (solved_rows_formed.1.typing.monoSignature prior_extends).substitute solvedArgs_typed
  have rhs : FormationSensitive.Judgment checkingRules context target display :=
    ConvertedConstructorPlaces.checks_sound (R := checkingRules) checkingDecoder declarationChoices 128 (by decide +kernel)
  refine ⟨⟨rhs.context,?_⟩,rhs,?_⟩
  · change FormationSensitive.Typing checkingRules context source principal
    have sourceEq : subst solvedArgs solvedLeft = source := by decide +kernel
    have displayEq : subst solvedArgs solvedIotaType = principal := by decide +kernel
    rwa [sourceEq,displayEq] at lhs
  · exact (Relation.EqvGen.rel _ _ (StepCore.betaPi (.var 4) child)).symm

theorem guest_reduction : TypedEquality.Reduces ResultFold.rules source target := by
  let method : Tower.Tm 4 := solvedMethod (.var 2)
  have iota : StepCore ResultFold.rules.computation ResultFold.rules.headEq source (.app method (.var 0)) :=
    .root (.declared ⟨IotaEvidence.solved _ _ _ _⟩)
  exact Relation.ReflTransGen.head iota (.single (.betaPi _ _))

theorem compiled_fold_reduces : TypedEquality.Reduces ResultFold.rules
    (TypedEquality.Normalization.appSpine (liftClosed foldTerm) [.var 3,.var 2,.var 1,child]) target :=
  (program_application ResultFold.rules _ _ _ _).trans guest_reduction

abbrev branch := CorpusSteps.VectorTree.foldBranch
def rows := [solved,branch]

theorem source_order : (selectModule Corpus.VectorTree.source).map (fun m => m.rules.map (·.name)) =
    some ["FoldSolved","FoldBranch"] := by decide +kernel

theorem two_rules : (StructuralConvertedPrograms.emitted heads scalars rows).length = 2 := by
  simp [StructuralConvertedPrograms.emitted,rows]

theorem both_qualified : ∀ row ∈ rows, row.Qualified checkingRules := by
  intro row mem
  rcases List.mem_cons.mp mem with rfl | other
  · exact solved_qualified
  · obtain rfl := List.mem_singleton.mp other
    exact ⟨CorpusSteps.VectorTree.qualified.left.monoSignature prior_extends,
      CorpusSteps.VectorTree.qualified.right.monoSignature prior_extends,.refl _⟩

def branchArgs : Sub Tower.Head 5 4 := subComp emptyChildren ResultFold.assignment

def leafProbe (a : Tower.Tm 4) : Probe rows 4 := ⟨⟨0,by decide⟩,ids,a⟩
def branchProbe (a : Tower.Tm 4) : Probe rows 4 := ⟨⟨1,by decide⟩,branchArgs,a⟩
abbrev branchType := subst branchArgs branch.leftType
def probes := [leafProbe principal,leafProbe display,branchProbe branchType,branchProbe display]

private abbrev checkCode {k : Nat} := FormationSensitiveChecking.conversionCheck (R := checkingRules) checkingDecoder (n := k)

def image (i : Fin 5) : FormationSensitiveElaboration.Submission Tower.Head checkingDecoder.Code 4 :=
  (FormationSensitiveElaboration.elaborate checkingRules checkingDecoder declarationChoices 128 context
    (emptyChildren i) (subst emptyChildren (Ctx.lookup ResultFold.context i))).get (by fin_cases i <;> decide +kernel)

private theorem images (i : Fin 5) : StructuralTypingReplay.check checkingRules checkCode context (emptyChildren i)
    (subst emptyChildren (Ctx.lookup ResultFold.context i)) (image i).term = true := by
  fin_cases i <;> decide +kernel

def branchCode (i : Fin 5) := (ResultFold.slotSubmission i).term.substitute
    StructuralFoldCaseTransport.ren StructuralFoldCaseTransport.sub emptyChildren (fun j => (image j).term)
    (ResultFold.assignment i) (subst ResultFold.assignment (Ctx.lookup branchContext i))

private theorem branchCode_ok (i : Fin 5) : StructuralTypingReplay.check checkingRules checkCode context
    (branchArgs i) (subst branchArgs (Ctx.lookup branchContext i)) (branchCode i) = true := by
  have was := (Bool.and_eq_true_iff.mp (ResultFold.slots_checked i)).2
  have now := StructuralTypingReplay.check_substitute StructuralFoldCaseTransport.ren StructuralFoldCaseTransport.sub
    checkingRules checkCode StructuralFoldCaseTransport.ren_checked StructuralFoldCaseTransport.sub_checked
    (ResultFold.slotSubmission i).term was emptyChildren (fun j => (image j).term) images
  change StructuralTypingReplay.check checkingRules checkCode context (subst emptyChildren (ResultFold.assignment i))
    (subst (fun j => subst emptyChildren (ResultFold.assignment j)) (Ctx.lookup branchContext i)) (branchCode i) = true
  exact (subst_comp emptyChildren ResultFold.assignment (Ctx.lookup branchContext i)) ▸ now

def branchEvidence (cv : StructuralFoldCaseTransport.Conversion 4) : Receipts.Instance checkingDecoder rows context :=
  ⟨⟨1,by decide⟩,branchArgs,⟨(image 0).context,branchCode⟩,cv⟩

private theorem branchEvidence_ok (cv : StructuralFoldCaseTransport.Conversion 4) :
    (branchEvidence cv).arguments.check (R := checkingRules) checkingDecoder = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · change FormationSensitiveChecking.ContextCode.check (R := checkingRules) checkingDecoder (Γ := context) (image 0).context = true
    decide +kernel
  · exact List.all_eq_true.mpr (fun i _ => branchCode_ok i)

def toCaller : StructuralFoldCaseTransport.Conversion 4 :=
  .single (.betaPi (.var 4) (branchApp NativeNaturalVectorFamilies.zeroTm (NativeNaturalVectorFamilies.vnilApp treeTm)))

abbrev LeafConversion := StructuralFoldCaseTransport.Conversion 4

def leafEvidence (cv : LeafConversion) : Receipts.Instance checkingDecoder rows context :=
  ⟨⟨0,by decide⟩,ids,⟨(image 0).context,fun _ => .var⟩,cv⟩

def leafCaller : LeafConversion := .single (.betaPi (.var 4) child)

private theorem leafEvidence_ok (cv : LeafConversion) :
    (leafEvidence cv).arguments.check (R := checkingRules) checkingDecoder = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · change FormationSensitiveChecking.ContextCode.check (R := checkingRules) checkingDecoder (Γ := context) (image 0).context = true
    decide +kernel
  · apply List.all_eq_true.mpr
    intro i _
    change StructuralTypingReplay.check checkingRules checkCode context (.var i) (subst ids (Ctx.lookup context i)) .var = true
    simp [subst_ids,StructuralTypingReplay.check]

/-- The leaf certificate uses the identity substitution. The branch reuses
the existing checked adapter by transporting it to these same four variables. -/
def offer (q : Probe rows 4) : Option (Receipts.Instance checkingDecoder rows context) :=
  if q.rule.val = 1 then some (branchEvidence (if q.display = display then toCaller else .refl branchType))
  else some (leafEvidence (if q.display = display then leafCaller else .refl principal))

def query := run (R := checkingRules) checkingDecoder context rows offer probes

private theorem verified (q : Probe rows 4) (c : Receipts.Instance checkingDecoder rows context)
    (supplied : offer q = some c) (whereAt : c.index = q.rule)
    (good : c.arguments.check (R := checkingRules) checkingDecoder = true)
    (converts : c.conversion.check checkingRules.headEq checkingDecoder.decode (subst c.assignment rows[c.index].leftType) q.display = true)
    (left : subst c.assignment rows[c.index].left = q.source)
    (right : subst c.assignment rows[c.index].right = q.target) :
    checked (R := checkingRules) checkingDecoder context rows offer q = true := by
  apply (Option.any_eq_true _ _).mpr
  refine ⟨c,supplied,Bool.and_eq_true_iff.mpr ⟨decide_eq_true whereAt,decide_eq_true ?_⟩⟩
  exact (StructuralConvertedPrograms.endpoints_iff (R := checkingRules) checkingDecoder rows context q.display q.source q.target c).mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨good,converts⟩,left,right⟩

private theorem leaf_offered (a : Tower.Tm 4) (cv : LeafConversion)
    (isCode : (if a = display then leafCaller else .refl principal) = cv)
    (accept : cv.check checkingRules.headEq checkingDecoder.decode principal a = true) :
    checked (R := checkingRules) checkingDecoder context rows offer (leafProbe a) = true := by
  refine verified _ (leafEvidence cv) ?_ rfl (leafEvidence_ok _) ?_ rfl rfl
  · change some (leafEvidence (if a = display then leafCaller else .refl principal)) = some (leafEvidence cv)
    rw [isCode]
  · change cv.check checkingRules.headEq checkingDecoder.decode (subst ids principal) a = true
    rwa [subst_ids]

private theorem branch_offered (a : Tower.Tm 4) (cv : LeafConversion)
    (isCode : (if a = display then toCaller else .refl branchType) = cv)
    (accept : cv.check checkingRules.headEq checkingDecoder.decode branchType a = true) :
    checked (R := checkingRules) checkingDecoder context rows offer (branchProbe a) = true := by
  refine verified _ (branchEvidence cv) ?_ rfl (branchEvidence_ok _) accept rfl rfl
  change some (branchEvidence (if a = display then toCaller else .refl branchType)) = some (branchEvidence cv)
  rw [isCode]

theorem accepted : probes.all (checked (R := checkingRules) checkingDecoder context rows offer) = true := by
  have p := leaf_offered principal (.refl principal) (if_neg (by decide +kernel)) (by decide +kernel)
  have d := leaf_offered display leafCaller (by simp) (by decide +kernel)
  have bp := branch_offered branchType (.refl branchType) (if_neg (by decide +kernel)) (by decide +kernel)
  have bd := branch_offered display toCaller (by simp) (by decide +kernel)
  simp only [probes,List.all_cons,p,d,bp,bd,List.all_nil,Bool.and_true]

theorem source_and_transform (q : Probe rows 4) (used : q ∈ probes) :
    InstanceAt checkingRules {r | r ∈ rows} context q.display q.source q.target ∧
    (wire 4).store (q.display,q.target) ∈ query ((wire 4).store (q.display,q.source)) := by
  have yes := List.all_eq_true.mp accepted q used
  exact ⟨checked_source (R := checkingRules) checkingDecoder context rows offer solved_qualified.left.context yes,
    checked_fires (R := checkingRules) checkingDecoder context rows offer probes q used yes⟩

def exactAnswers := probes.map fun q => query ((wire 4).store (q.display,q.source)) == [(wire 4).store (q.display,q.target)]

abbrev wrongSource : Tower.Tm 4 := fold (.var 3) (.var 2) (.var 1) (solvedApp NativeNaturalVectorFamilies.zeroTm)

/-- The leaf argument here is a Nat in the position requiring Answer. -/
theorem wrong_answer (out : NamesOnTheStep.Expr) : out ∉ query ((wire 4).store (display,wrongSource)) := by
  apply missing_source (R := checkingRules) checkingDecoder context rows offer probes accepted
  have absent : probes.all (fun q => decide (q.source ≠ wrongSource)) = true := by decide +kernel
  exact fun q h => of_decide_eq_true (List.all_eq_true.mp absent q h)

end VectorTree

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralFoldCases
