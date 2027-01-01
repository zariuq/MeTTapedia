module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogApplication
public import Mettapedia.OSLF.MeTTaIL.GeneralExecutionAdmission

/-! The ground kernel's kept membership premises can use an immutable finite
provider. The provider/store correspondence is explicit: the operation below
does not change the general execution-admission policy. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog.QueryKernel

open Mettapedia.OSLF.MeTTaIL Syntax Match Engine

def relation : String := "datalog:known-fact"

def premise : Premise := .relationQuery relation [.fvar "element"]

/-- This lowering retains the actual authored left side, right side and
typing context, replacing only the kept membership operation. -/
def application : RewriteRule :=
  {Kernel.applicationRule with premises := [.forAll "B" "element" premise]}

def language : LanguageDef.Source := {Kernel.language with rewrites := [application]}

theorem application_byCapture : ReferenceStep.readsByCapture application = true := by decide +kernel

theorem application_leftByCapture : ReferenceStep.leftByCapture application = true := by decide +kernel

theorem application_left : application.left = Kernel.applicationRule.left := by simp only [application]

theorem application_right : application.right = Kernel.applicationRule.right := by simp only [application]

def provider (known : List Pattern) : GeneralPremise.ProviderSnapshot where
  signatures := [⟨relation, [.base "DlGroundAtomData"], [.input]⟩]
  rows := known.map fun fact => ⟨relation, [fact]⟩

def environment (known : List Pattern) : RelationEnv where
  tuples := fun requested _ => if requested = relation then known.map (fun fact => [fact]) else []

theorem query_answers_exact (known : List Pattern) (initial result : Bindings) (element : Pattern)
    (bound : initial.lookup "element" = some element) :
    result ∈ premiseStepWithEnv (environment known) language initial premise ↔
      result = initial ∧ element ∈ known := by
  simp only [premise, premiseStepWithEnv, relationQueryStep]
  have builtin : builtinRelationTuples language relation
      ([.fvar "element"].map (applyBindings initial)) = [] := by rfl
  rw [builtin]
  simp only [environment, List.nil_append, List.mem_flatMap]
  constructor
  · rintro ⟨tuple, member, output⟩
    obtain ⟨fact, present, rfl⟩ := List.mem_map.mp member
    by_cases same : element = fact
    · subst fact
      simp [matchRelationArgs, matchRelationArgument, bound, mergeBindings] at output
      exact ⟨output, present⟩
    · simp [matchRelationArgs, matchRelationArgument, bound, same] at output
  · rintro ⟨rfl, present⟩
    refine ⟨[element], List.mem_map.mpr ⟨element, present, rfl⟩, ?_⟩
    simp [matchRelationArgs, matchRelationArgument, bound, mergeBindings]

open ReferenceStep

def localFrame := Inputs.schematic.localSites (Inputs.schematic.start application) "B" "element" premise

private theorem current (initial : Bindings) (t : Pattern) :
    (localFrame.sending initial 0 "element" [] localFrame.depth).act t = some t := by
  have depth : localFrame.depth = 0 := by decide +kernel
  have site : localFrame.address = none := by decide +kernel
  have element : captureDepth "element" 0 localFrame.sites = some 0 := by decide +kernel
  simp [Frame.sending,Frame.resolveUse,Frame.forward,atUse,depth,site,element,
    Passage.act,moveBVars,Substitution.liftBVars_zero]

/-- At the scoped column the requested value retains its spelling,
while an alpha-equivalent provider reply can discharge the check. -/
theorem scoped_answers (known : List Pattern) (initial result : Bindings) (x : Pattern)
    (bound : initial.lookup "element" = some x) :
    result ∈ Guard.observe (some localFrame) (environment known) language initial premise ↔
      result = initial ∧ Kernel.Member x known := by
  have request : localFrame.offer initial 0 [.fvar "element"] = some [x] := by
    obtain ⟨⟨name,value⟩,atKey,rfl⟩ := Option.map_eq_some_iff.mp bound
    rw [Frame.offer,Frame.instantiate,atKey]
    simp only [current,Frame.offer,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  have builtin : builtinRelationTuples language relation [x] = [] := by rfl
  rw [premise,Guard.read_query,Guard.query]
  simp only [Guard.provided,Guard.offer,request,builtin,environment,ite_true,List.nil_append,
    List.mem_flatMap,List.mem_map]
  have accepted (y : Pattern) :
      result ∈ (Guard.accept (some localFrame) initial [.fvar "element"] [y]).filterMap
        (mergeBindings initial) ↔ result = initial ∧ y.AlphaEquiv x := by
    simp only [Guard.accept,Frame.readFields,Frame.receive,bound,current,Option.any_some]
    by_cases h : Frame.agrees y x
    · simp [Frame.agrees_iff.mp h,h,mergeBindings]
    · simp [h,mt Frame.agrees_iff.mpr h]
  constructor
  · rintro ⟨_,⟨fact,seen,rfl⟩,hit⟩
    obtain ⟨eq,same⟩ := (accepted fact).mp hit
    exact ⟨eq,fact,seen,same⟩
  · rintro ⟨eq,fact,seen,same⟩
    exact ⟨[fact],⟨fact,seen,rfl⟩,(accepted fact).mpr ⟨eq,same⟩⟩

theorem member_query (known : List Pattern) (initial : Bindings) (x : Pattern) :
    (∃ d result, PremiseValid (environment known) language localFrame
      (bindParameter initial "element" x) premise d result) ↔ Kernel.Member x known := by
  let bs := bindParameter initial "element" x
  have bound : bs.lookup "element" = some x := by simp [bs,bindParameter,Bindings.lookup]
  constructor
  · rintro ⟨d,out,valid⟩
    unfold premise at valid
    cases valid with
    | base _ hit => exact ((scoped_answers known bs out x bound).mp hit).2
    | step ends => cases ends
  · intro yes
    exact ⟨.base bs,bs,.base rfl ((scoped_answers known bs bs x bound).mpr ⟨rfl,yes⟩)⟩

theorem application_step_exact (identifier grounding conclusion : Pattern)
    (premises known : List Pattern) (target : Pattern) :
    Step (environment known) language
      (Kernel.groundApplication identifier grounding conclusion premises known) target ↔
      target = Kernel.groundResult identifier grounding conclusion premises known ∧
        ∀ x ∈ premises, Kernel.Member x known := by
  have found : language.rewrites[0]? = some application := by rfl
  refine (Kernel.application_readback (environment known) found application_left application_right
    application_leftByCapture (by decide +kernel) (by decide +kernel)
    (guard := premise) rfl identifier grounding conclusion premises known ?_ target).trans ?_
  · intro i q atRule _ _
    exact List.mem_singleton.mp (List.mem_of_getElem? atRule)
  · exact and_congr_right (fun _ => forall_congr' (fun x => imp_congr_right
      (fun _ => member_query known _ x)))

theorem application_step_of_all (identifier grounding conclusion : Pattern) (premises known : List Pattern)
    (present : ∀ element ∈ premises, element ∈ known) :
    Step (environment known) language
      (Kernel.groundApplication identifier grounding conclusion premises known)
      (Kernel.groundResult identifier grounding conclusion premises known) :=
  (application_step_exact ..).mpr ⟨rfl,fun x mem => Kernel.Member.of_mem (present x mem)⟩

theorem lowering_exact (original : RelationEnv) (identifier grounding conclusion : Pattern)
    (premises known : List Pattern) (target : Pattern) :
    ReferenceStep.Step original Kernel.language
        (Kernel.groundApplication identifier grounding conclusion premises known) target ↔
      ReferenceStep.Step (environment known) language
        (Kernel.groundApplication identifier grounding conclusion premises known) target := by
  rw [Kernel.application_step_exact, application_step_exact]

def snapshot (freeTypes : List (String × TypeExpr)) (known : List Pattern) :
    GeneralExecutionAdmission.Snapshot := ⟨language, freeTypes, provider known⟩

def permissions : GeneralExecutionAdmission.Permissions :=
  {sites := .rootOnly, includeDerivedEquations := false}

def plan (freeTypes : List (String × TypeExpr)) (known : List Pattern) : GeneralExecutionAdmission.Plan :=
  GeneralExecutionAdmission.compile (snapshot freeTypes known) permissions

#print axioms query_answers_exact
#print axioms scoped_answers
#print axioms application_step_of_all
#print axioms application_step_exact
#print axioms lowering_exact

end Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog.QueryKernel
