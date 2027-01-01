module

public import Mettapedia.GSLT.Compilation.Correctness.CaptureAdmissibility
public import Mettapedia.GSLT.Compilation.Correctness.RuleResultControls
public import Mettapedia.GSLT.LanguageDef.TypedSlotFormation

/-!
# A collection supplied by a premise

The child returns the identity on bags. The parent applies that
answer to three occurrences under two different people. The result
has the two votes of the first person and one of the second.
Moving the value by depth alone would leave an unresolved tail.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedTemplate.Examples

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Mettapedia.GSLT.LanguageDef WellSorted TypedSlots CollectionRun
open OccurrenceDependencies.Controls (person two first second)
open CollectionRun.Controls (batch closed row)
open CollectionRun.Controls.AppliedBag (emptyBucket splice stored caller)
open ScopedPatterns
open Mettapedia.OSLF.Binding BindingSyntax

def poll : Pattern := .lambda none emptyBucket
def reply : Pattern := .lambda none (.fvar "xs")
def supplyRule : RewriteRule where
  name := "Give"
  typeContext := []
  premises := []
  left := poll
  right := caller

def spec : RuleBindingSpec where
  dependencies := [("xs",[batch])]
  occurrences := [
    ⟨"xs",.premise 0 0 1,[0],[.bvar 0]⟩,
    ⟨"xs",.right,[0,0],[second]⟩]

def receive : RewriteRule where
  name := "Read"
  typeContext := [("xs",batch)]
  premises := [.congruence poll reply]
  left := .multiLambda 2 [] emptyBucket
  right := .multiLambda 2 [] splice
  bindings := some spec

def lang : LanguageDef.Source := {CollectionRun.Controls.language with rewrites := [receive,supplyRule]}

def proof : Witness := .premiseStep (.rule 1 [] []) caller stored stored
def env := Engine.RelationEnv.empty
def goal : Pattern := .multiLambda 2 [] second
def resultSort := TypeExpr.arrow (.multiBinder person) batch

theorem reached :
    admittedFor receive spec = true ∧ admittedCalls receive spec = true ∧
    Inputs.schematic.matchLeft receive receive.left = [[]] ∧
    captureDepth "xs" 0 receive.left = none ∧
    captureDepth "xs" 0 (Inputs.schematic.sites receive) = some 1 ∧
    checkPremises env lang (Inputs.schematic.start receive) [] receive.premises [proof] =
      some stored := by decide +kernel

def accepts (origin : List TypeExpr) (bs : Bindings) (kind : Option CollType) :=
  Check.accepts lang closed [] origin receive spec bs "xs" [0,0] two batch kind

theorem correct_slot :
    accepts [batch] stored (some .hashBag) = true ∧
    accepts [person] stored (some .hashBag) = false ∧
    accepts [batch] stored (some .vec) = false ∧
    accepts [batch] [] (some .hashBag) = false ∧
    accepts [batch] [("xs",.bvar 1)] (some .hashBag) = false := by decide +kernel

theorem typed : RestAwareTyping.HasType lang (FreeTypeContext.ofList receive.typeContext) []
    receive.right resultSort :=
  .multiLambda (.collection (.nil _ _) rfl)

theorem coveredAtResult : Covers lang (FreeTypeContext.ofList receive.typeContext)
    (Declared lang closed [] receive spec stored) [] [] receive.right resultSort :=
  Check.applies (origins := fun _ => [batch])
    (Covers.multi (Covers.remainder (t := person) rfl correct_slot.1))

theorem steps : ∃ v : Term (signatureOf lang) [] resultSort,
    StepValid env lang receive.left (.rule 0 [] [proof]) (erase v) ∧ erase v = goal := by
  have matched : [] ∈ Inputs.schematic.matchLeft receive receive.left := by
    rw [reached.2.2.1]
    exact List.mem_cons_self
  have checks := (checkPremises_eq_some_iff env lang [proof]).mp reached.2.2.2.2.2
  obtain ⟨v,t,instanceOf,eq,valid,_⟩ := IntrinsicTemplate.typed_step (i := ⟨0,by decide⟩)
    (r := receive) rfl rfl matched checks typed rfl coveredAtResult
  have value : (IntrinsicTemplate.instantiate 0 (bodies receive spec stored []) (resultArgs receive spec stored)
      [] 0 receive.right).map PatternPresentation.erase = some goal := by decide +kernel
  change IntrinsicTemplate.instantiate 0 (bodies receive spec stored []) (resultArgs receive spec stored)
    [] 0 receive.right = some t at instanceOf
  rw [instanceOf,Option.map_some,eq] at value
  rw [eq] at valid
  exact ⟨v,valid,Option.some.inj value⟩

theorem raw_diverges :
    ResultDependencies.eligible receive stored = false ∧
    applyBindingsMoved? (Inputs.schematic.sites receive) stored 0 receive.right = some receive.right ∧
    ruleReduct? receive stored .schematic = some goal ∧
    receive.right ≠ goal := by decide +kernel

theorem wrong_counts_rejected :
    checkStep env lang receive.left (.rule 0 [] [proof]) ≠ some (.multiLambda 2 [] first) ∧
    checkStep env lang receive.left (.rule 0 [] [.premiseStep (.rule 1 [] []) poll stored stored]) =
      none := by decide +kernel

namespace AtRequest

open CollectionRun.Controls.AppliedBag (here fill captured)

def received : Cell CollectionRun.Controls.language closed [] two batch where
  ds := [batch]
  origin := [batch]
  body := CollectionRun.Controls.unknown
  binders := CollectionRun.Controls.AppliedBag.source
  invertible := by unfold CollectionRun.Invertible; decide
  args := CollectionRun.Controls.supply

def useArgs := written fill CollectionRun.Controls.AppliedBag.spec (.premise 0 0 1)

theorem request_slot : Applies CollectionRun.Controls.language closed [] stored captured
    useArgs (here.sending stored 1) "xs" [0,0] two batch (some .hashBag) := by
  refine ⟨received,⟨rfl,rfl,rfl,(OccurrenceDependencies.difference_none _ _).mpr rfl⟩,?_⟩
  intro k eq
  cases eq
  exact ⟨person,rfl,row,rfl⟩

theorem request_run :
    ∃ t : PatternPresentation.Execution.Value 0,
      IntrinsicTemplate.instantiate 0 captured useArgs [] 0 receive.right = some t ∧
      here.instantiate 1 stored [] 0 receive.right = some (PatternPresentation.erase t) ∧
      PatternPresentation.erase t = goal := by
  have sorted : RestAwareTyping.HasType CollectionRun.Controls.language
      (FreeTypeContext.ofList fill.typeContext) [] receive.right resultSort :=
    .multiLambda (.collection (.nil _ _) rfl)
  have valid : Covers CollectionRun.Controls.language (FreeTypeContext.ofList fill.typeContext)
      (Applies CollectionRun.Controls.language closed [] stored captured useArgs (here.sending stored 1))
      [] [] receive.right resultSort :=
    Covers.multi (Covers.remainder (t := person) rfl request_slot)
  obtain ⟨_,v,ok,_,done⟩ := IntrinsicTemplate.typed_field 1 [] sorted rfl valid
  exact ⟨v,ok,done,Option.some.inj (done.symm.trans CollectionRun.Controls.AppliedBag.requests.2.1)⟩

end AtRequest

namespace Outward

open ResultDependencies.Examples (outward outwardSpec assigned)

def result := TypeExpr.arrow person person

def passes (i : ℕ) :=
  Check.accepts lang closed [] two outward outwardSpec (assigned i) "x" [0] [person] person none

theorem selected : passes 1 = true ∧ passes 0 = false := by decide +kernel

theorem result_from_outer : ∃ v : OpenPattern lang closed [] result,
    ScopedRuleMatching.reduct? outward outwardSpec 0 (bodies outward outwardSpec (assigned 1) []) =
      some v.val ∧ ruleReduct? outward (assigned 1) .schematic = some v.val := by
  have ht : RestAwareTyping.HasType lang (FreeTypeContext.ofList outward.typeContext) [] outward.right result :=
    .lambda (.fvar rfl)
  have valid : Covers lang (FreeTypeContext.ofList outward.typeContext)
      (Declared lang closed [] outward outwardSpec (assigned 1)) [] [] outward.right result :=
    Check.applies (origins := fun _ => two) (Covers.lambda (Covers.free selected.1))
  exact declared_static rfl rfl ht rfl valid

/-- Forgetting the nearest binder would change the owner of the only
index in this body. The intrinsic computation refuses it. -/
theorem rejected : IntrinsicTemplate.instantiate 0 (bodies outward outwardSpec (assigned 0) [])
    (written outward outwardSpec .right) [] 0 outward.right = none := by
  apply (IntrinsicTemplate.written_refusal _ _ _ _ _ _ _ _ rfl).mpr
  decide +kernel

end Outward

namespace Computed

open ResultDependencies.Examples (choose chooseSpec final ann initial)

def voters : LanguageDef.Source := {lang with rewrites := [choose], terms :=
  [{label := "Ann", category := "Person", params := [], syntaxPattern := [.terminal "ann"]}]}

def acceptsReply (bs : Bindings) :=
  Check.accepts voters closed [] [person] choose chooseSpec bs "f" [0] [person] person none

theorem final_operands :
    acceptsReply (final (.bvar 0)) = true ∧ acceptsReply (final ann) = true ∧
    acceptsReply initial = false ∧ acceptsReply (final emptyBucket) = false := by decide +kernel

theorem applies_answer :
    ∃ v : OpenPattern voters closed [] (.arrow person person),
      ruleReduct? choose (final ann) .schematic = some v.val ∧ v.val = .lambda none ann := by
  have ht : RestAwareTyping.HasType voters (FreeTypeContext.ofList choose.typeContext) [] choose.right
      (.arrow person person) := .lambda (.fvar rfl)
  have valid : Covers voters (FreeTypeContext.ofList choose.typeContext)
      (Declared voters closed [] choose chooseSpec (final ann)) [] [] choose.right (.arrow person person) :=
    Check.applies (origins := fun _ => [person]) (Covers.lambda (Covers.free final_operands.2.1))
  obtain ⟨v,_,done,_⟩ := declared_result rfl ht rfl valid
  exact ⟨v,done,Option.some.inj (done.symm.trans ResultDependencies.Examples.argument_matters.2.2.2.1)⟩

end Computed

namespace Implicit

open CaptureComparison
open OccurrenceDependencies.Controls (rule replies)
open ResultDependencies.Examples (assigned outward outwardSpec)

def empty : Bindings := [("votes",emptyBucket)]

def mayKeep (bs : Bindings) :=
  allows CollectionRun.Controls.language closed [] two rule OccurrenceDependencies.Controls.spec bs
    rule.left "votes" [0,0] two batch (some .hashBag)

/-- The two spines exchange voter identities. The empty sequence
reads neither identity, so its body is unchanged. -/
theorem unused :
    ResultDependencies.eligible rule empty = false ∧ mayKeep empty = true ∧
      mayKeep replies = false := by decide +kernel

theorem safe_empty : ruleReduct? rule empty .schematic = some (applyRuleBindings rule empty) := by
  have ht : RestAwareTyping.HasType CollectionRun.Controls.language (FreeTypeContext.ofList rule.typeContext)
      [] rule.right resultSort := .multiLambda (.collection (.nil _ _) rfl)
  have safe : Covers CollectionRun.Controls.language (FreeTypeContext.ofList rule.typeContext)
      (Safe CollectionRun.Controls.language closed [] (fun _ => two) rule
        OccurrenceDependencies.Controls.spec empty rule.left) [] [] rule.right resultSort :=
    Covers.multi (Covers.remainder (t := person) rfl unused.2.1)
  exact rule_application rfl ht rfl safe

theorem shortening_requires_subtraction :
    Check.accepts lang closed [] two outward outwardSpec (assigned 1) "x" [0] [person] person none ∧
    allows lang closed [] two outward outwardSpec (assigned 1) outward.left "x" [0] [person] person none =
      false ∧
    applyRuleBindings outward (assigned 1) = .lambda none (.bvar 1) ∧
    ruleReduct? outward (assigned 1) .schematic = some (.lambda none (.bvar 0)) := by decide +kernel

theorem first_error :
    ((Check.read lang closed [] [batch] receive spec stored "xs" [0,0] two batch (some .hashBag)).bind
      fun c => disagreement receive.left c "xs") = some 0 := by decide +kernel

end Implicit

end Mettapedia.GSLT.Compilation.Correctness.TypedTemplate.Examples
