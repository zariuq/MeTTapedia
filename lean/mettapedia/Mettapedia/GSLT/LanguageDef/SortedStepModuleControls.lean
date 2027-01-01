module

public import Mettapedia.GSLT.LanguageDef.SortedStepCompleteness
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepAgreement
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.CHRGroundKernel
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.CHRGroundKernel
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-!
# Authored rules that splice a variable bound as a whole value

Three authored presentations splice into a collection a variable bound as a
whole value, not matched as a rest:

* the ground CHR kernel's `RestoreCons` binds `result` as the store of its
  premise's target and returns `{head, ...result}`;
* Python's `StepEvalVar` binds the read footprint `rF` as a whole set argument
  and returns `#{varName, ...rF}`;
* Soufflé's `ApplyInstance` binds the known facts `known` as a whole set
  argument and returns `#{conclusion, ...known}`.

Each presentation is read from its authored `.module` source.  Each control
keeps the presentation's grammar and the rules its step uses: the rule itself
and, for `RestoreCons` and `ApplyInstance`, the rule their premise steps by
(`RestoreNil`, `Membership`).  In a context of free atoms of base sorts, the
reference step of each rule from an object term is sorted by
`step_iff_sortedStep`, over the collection-free contexts.

`ApplyInstance` has a universal premise whose body is a step: each premise fact
of the instance is known, `Membership` stepping `HasFact` to `FactPresent`.  The
step reads the body at each element of the instance's premises, under the
engine's own evaluator; the inner `Membership` steps are sorted with the
parameter at the element type `DlGroundAtomData`.  The reference step of the
two-rule presentation agrees (`apply_reference_step`), and an instance with a
premise fact that is not known takes no step under either
(`unknown_premise_no_step`, `unknown_premise_no_reference_step`).  The
parameter is declared in the rule's type context and is not a variable of its
instances (`applyInstance_quantified`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.LanguageDef.SortedRewritingModuleControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile contextualStep_iff_step bindParameter)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.SortedRewritingControls (base base_sorted)
open Mettapedia.GSLT.LanguageDef.ModuleFormat (CHRKernel.language CHRKernel.restore)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- A presentation's grammar with those of its rules that carry the given names. -/
def restrictTo (language : LanguageDef.Source) (names : List String) : LanguageDef.Source :=
  { language with rewrites := language.rewrites.filter fun rule => names.contains rule.name }

/-- A restriction keeps the grammar and takes its rules from the presentation. -/
theorem restrictTo_authored (language : LanguageDef.Source) (names : List String) :
    (restrictTo language names).terms = language.terms ∧
      ∀ rule ∈ (restrictTo language names).rewrites, rule ∈ language.rewrites :=
  ⟨rfl, fun _ member => (List.mem_filter.mp member).1⟩

/-! ## CHR: the restored store, bound by a step premise -/

/-- The authored CHR kernel's grammar with its two restoring rules, quoted. -/
def chrRestoreLanguage : LanguageDef.Source :=
  module_language_view% (some (restrictTo CHRKernel.language ["RestoreNil", "RestoreCons"]))

theorem chrRestoreLanguage_exact :
    restrictTo CHRKernel.language ["RestoreNil", "RestoreCons"] = chrRestoreLanguage := by
  decide +kernel

/-- Two occurrences, as free atoms. -/
def occurrenceAtoms : FreeTypeContext :=
  FreeTypeContext.ofList [("o1", .base "ChrOccurrenceData"), ("o2", .base "ChrOccurrenceData")]

def restoreDataSort : TypeExpr := .base "ChrRestoreData"

theorem chrRestoreLanguage_valid : chrRestoreLanguage.validate = [] := by decide_cbv

theorem chrRestoreLanguage_choice : CollectionChoiceDeterministic chrRestoreLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem chrRestoreLanguage_typesRedexes :
    TypesRedexes [] chrRestoreLanguage occurrenceAtoms (collectionFreeContexts occurrenceAtoms) := by
  intro rule member
  simp only [chrRestoreLanguage, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ruleTypesRedexes_of_headed chrRestoreLanguage_valid (scope := BinderScope.empty)
      (ruleType := restoreDataSort) (MatchSorted.of_premiseFree
        (ruleTyping_of_check (by decide +kernel)) (by decide +kernel) (by decide +kernel)
        (by decide_cbv) fun name _ => .inr (emptyScope_splices name))
      (exists_apply_of_constructorHeaded (by decide +kernel))
  · exact ruleTypesRedexes_of_headed chrRestoreLanguage_valid (scope := BinderScope.empty)
      (ruleType := restoreDataSort) ⟨ruleTyping_of_check (by decide +kernel),
        premisesTyped_of_check (binders := []) (type := restoreDataSort) (by decide +kernel)
          (fun _ inside => inside) (by decide +kernel),
        by decide +kernel, by decide_cbv, by decide_cbv,
        fun name _ => .inr (emptyScope_splices name)⟩
      (exists_apply_of_constructorHeaded (by decide +kernel))

/-- `restore [o1] {o2}`. -/
def chrSource : Pattern := CHRKernel.restore [.fvar "o1"] [.fvar "o2"]

/-- `restored {o1, o2}`. -/
def chrTarget : Pattern :=
  .apply "ChrRestored" [.apply "ChrStore" [.collection .hashBag [.fvar "o1", .fvar "o2"] none]]

/-- The reference step: the premise restores `{o2}` by `RestoreNil`, binds the
restored store to `result`, and `RestoreCons` splices it. -/
theorem chr_raw_step : Step base chrRestoreLanguage chrSource chrTarget :=
  ⟨2, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩

/-- **Positive, CHR.**  The authored `RestoreCons` step is sorted by the
theorem. -/
theorem chr_raw_step_sorted :
    SortedStep base chrRestoreLanguage occurrenceAtoms [] restoreDataSort chrSource chrTarget :=
  (step_iff_sortedStep chrRestoreLanguage_valid chrRestoreLanguage_choice (base_sorted _ _)
    chrRestoreLanguage_typesRedexes (collectionFree_ofList (by decide +kernel))
    (checkOpenPatternWellSorted_sound (by decide +kernel))).mp chr_raw_step

/-! ## Python: the read footprint, bound as a whole argument -/

namespace PythonAuthoring
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/module/gold/Python/Semantics.module"
end PythonAuthoring

def pythonLanguage : LanguageDef.Source :=
  module_language_view% PythonAuthoring.PythonSemanticsGSLT.language.toOption

theorem pythonLanguage_exact :
    PythonAuthoring.PythonSemanticsGSLT.language.toOption = some pythonLanguage := by
  decide +kernel

/-- The authored Python semantics' grammar with `StepEvalVar`, quoted. -/
def evalVarLanguage : LanguageDef.Source :=
  module_language_view% (some (restrictTo pythonLanguage ["StepEvalVar"]))

theorem evalVarLanguage_exact : restrictTo pythonLanguage ["StepEvalVar"] = evalVarLanguage := by
  decide +kernel

/-- One local variable, as a free atom. -/
def localAtoms : FreeTypeContext := FreeTypeContext.ofList [("x", .base "LocalVar")]

def stateSort : TypeExpr := .base "PyState"

set_option maxHeartbeats 2000000 in
theorem evalVarLanguage_valid : evalVarLanguage.validate = [] := by decide_cbv

theorem evalVarLanguage_choice : CollectionChoiceDeterministic evalVarLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem evalVarLanguage_typesRedexes :
    TypesRedexes [] evalVarLanguage localAtoms (collectionFreeContexts localAtoms) := by
  intro rule member
  simp only [evalVarLanguage, List.mem_singleton] at member
  subst member
  exact ruleTypesRedexes_of_headed evalVarLanguage_valid (scope := BinderScope.empty)
    (ruleType := stateSort) (MatchSorted.of_premiseFree
      (ruleTyping_of_check (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide_cbv) fun name _ => .inr (emptyScope_splices name))
    (exists_apply_of_constructorHeaded (by decide +kernel))

def emptySet : Pattern := .collection .hashSet [] none

def footprint (reads : List Pattern) : Pattern :=
  .apply "Footprint" [.apply "RefFootprintSet" [emptySet], .apply "RefFootprintSet" [emptySet],
    .apply "VarFootprintSet" [.collection .hashSet reads none], .apply "VarFootprintSet" [emptySet]]

def frame : Pattern :=
  .apply "FrameStore" [.collection .hashBag [.apply "FrameBinding" [.fvar "x", .apply "PyValNone" []]]
    none]

/-- Evaluating the variable `x`, bound to `None`, with nothing read yet. -/
def evalVarSource : Pattern :=
  .apply "PyStateConfig" [.apply "HeapStore" [.collection .hashBag [] none], frame,
    .apply "StackEmpty" [], .apply "KEvalExpr" [.apply "PyVar" [.fvar "x"], .apply "KDone" []],
    footprint []]

/-- `None` pushed, and `x` read. -/
def evalVarTarget : Pattern :=
  .apply "PyStateConfig" [.apply "HeapStore" [.collection .hashBag [] none], frame,
    .apply "StackPush" [.apply "PyValNone" [], .apply "StackEmpty" []], .apply "KDone" [],
    footprint [.fvar "x"]]

theorem evalVar_raw_step : Step base evalVarLanguage evalVarSource evalVarTarget :=
  ⟨1, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩

/-- **Positive, Python.**  The authored `StepEvalVar` step is sorted by the
theorem. -/
theorem evalVar_raw_step_sorted :
    SortedStep base evalVarLanguage localAtoms [] stateSort evalVarSource evalVarTarget :=
  (step_iff_sortedStep evalVarLanguage_valid evalVarLanguage_choice (base_sorted _ _)
    evalVarLanguage_typesRedexes (collectionFree_ofList (by decide +kernel))
    (checkOpenPatternWellSorted_sound (by decide +kernel))).mp evalVar_raw_step

/-! ## Soufflé: the known facts, bound as a whole argument -/

namespace SouffleAuthoring
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/module/gold/SouffleDatalog/GroundKernel.module"
end SouffleAuthoring

def souffleLanguage : LanguageDef.Source :=
  module_language_view% SouffleAuthoring.GroundKernel.language.toOption

theorem souffleLanguage_exact :
    SouffleAuthoring.GroundKernel.language.toOption = some souffleLanguage := by
  decide +kernel

/-- The authored Soufflé ground kernel's grammar with `Membership` and
`ApplyInstance`, quoted. -/
def applyLanguage : LanguageDef.Source :=
  module_language_view% (some (restrictTo souffleLanguage ["Membership", "ApplyInstance"]))

theorem applyLanguage_exact :
    restrictTo souffleLanguage ["Membership", "ApplyInstance"] = applyLanguage := by
  decide +kernel

/-- The parameter `element` of the universal premise is declared, and is not a
variable of the rule's instances. -/
theorem applyInstance_quantified : ∀ rule ∈ applyLanguage.rewrites, rule.name = "ApplyInstance" →
    ("element", TypeExpr.base "DlGroundAtomData") ∈ rule.typeContext ∧
      ("element", TypeExpr.base "DlGroundAtomData") ∉ instanceContext rule := by
  decide +kernel

/-- A clause ordinal, a grounding and two ground atoms, as free atoms. -/
def groundAtoms : FreeTypeContext :=
  FreeTypeContext.ofList [("id", .base "DlClauseOrdinal"), ("g", .base "DlGrounding"),
    ("c", .base "DlGroundAtomData"), ("f", .base "DlGroundAtomData")]

def inferenceSort : TypeExpr := .base "DlInference"

theorem applyLanguage_valid : applyLanguage.validate = [] := by decide_cbv

theorem applyLanguage_choice : CollectionChoiceDeterministic applyLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem applyLanguage_typesRedexes :
    TypesRedexes [] applyLanguage groundAtoms (collectionFreeContexts groundAtoms) := by
  intro rule member
  simp only [applyLanguage, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ruleTypesRedexes_of_headed applyLanguage_valid (scope := BinderScope.empty)
      (ruleType := inferenceSort) (MatchSorted.of_premiseFree
        (ruleTyping_of_check (by decide +kernel)) (by decide +kernel) (by decide +kernel)
        (by decide_cbv) fun name _ => .inr (emptyScope_splices name))
      (exists_apply_of_constructorHeaded (by decide +kernel))
  · exact ruleTypesRedexes_of_headed applyLanguage_valid (scope := BinderScope.empty)
      (ruleType := inferenceSort) ⟨ruleTyping_of_check (by decide +kernel),
        premisesTyped_of_check (binders := []) (type := inferenceSort) (by decide +kernel)
          (fun _ inside => inside) (by decide +kernel),
        by decide +kernel, by decide_cbv, by decide_cbv,
        fun name _ => .inr (emptyScope_splices name)⟩
      (exists_apply_of_constructorHeaded (by decide +kernel))

/-- The instance with conclusion `c`, the given premise facts, and the given
known facts. -/
def instanceSource (premises known : List Pattern) : Pattern :=
  .apply "ApplyGround" [.apply "GroundRule" [.fvar "id", .fvar "g", .fvar "c",
      .apply "GroundBody" [.collection .vec premises none]],
    .apply "FactStore" [.collection .hashSet known none]]

/-- Applying the instance with conclusion `c` and the single premise `f`, with
`f` known. -/
def applySource : Pattern := instanceSource [.fvar "f"] [.fvar "f"]

/-- The derivation key, and `c` added to the known facts. -/
def applyTarget : Pattern :=
  .apply "GroundApplied" [.apply "GroundKey" [.fvar "id", .fvar "g",
      .apply "GroundBody" [.collection .vec [.fvar "f"] none]],
    .apply "FactStore" [.collection .hashSet [.fvar "c", .fvar "f"] none]]

/-- **Positive, a universal premise under the engine.**  The body steps by
`Membership` at the one premise fact. -/
theorem apply_raw_step : Step base applyLanguage applySource applyTarget :=
  ⟨2, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩

/-- **Positive, Soufflé.**  The authored `ApplyInstance` step is sorted by the
theorem. -/
theorem apply_raw_step_sorted :
    SortedStep base applyLanguage groundAtoms [] inferenceSort applySource applyTarget :=
  (step_iff_sortedStep applyLanguage_valid applyLanguage_choice (base_sorted _ _)
    applyLanguage_typesRedexes (collectionFree_ofList (by decide +kernel))
    (checkOpenPatternWellSorted_sound (by decide +kernel))).mp apply_raw_step

/-- Both relations read the presentation alike. -/
theorem applyLanguage_aligned : ReferenceProfile applyLanguage := by
  unfold ReferenceProfile
  decide +kernel

/-- A proof of the instance with its actual captured store and the
membership witness used under the quantified premise. -/
def knownInstance : Mettapedia.OSLF.MeTTaIL.ReferenceStep.Witness :=
  let v := Pattern.fvar "f"
  let initial : Bindings := [("known",.collection .hashSet [v] none),
    ("grounding",.fvar "g"),("B",.collection .vec [v] none),
    ("conclusion",.fvar "c"),("identifier",.fvar "id")]
  let child : Bindings := [("rest",.collection .hashSet [] none),("fact",v)]
  .rule 1 initial [.forAll [.premiseStep (.rule 0 child []) (.apply "FactPresent" []) []
    (bindParameter initial "element" v)]]

theorem apply_reference_step :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step RelationEnv.empty applyLanguage applySource applyTarget :=
  ⟨knownInstance, (Mettapedia.OSLF.MeTTaIL.ReferenceStep.checkStep_eq_some_iff _ _ _).mp
    (by decide +kernel)⟩

/-- An instance with premise facts `f` and `c`, of which only `f` is known. -/
def unknownSource : Pattern := instanceSource [.fvar "f", .fvar "c"] [.fvar "f"]

/-- Asking whether the store `{f}` has the fact `c`. -/
def unknownFact : Pattern :=
  .apply "HasFact" [.apply "FactStore" [.collection .hashSet [.fvar "f"] none], .fvar "c"]

/-- `HasFact` of a fact not in the store takes no step: no rule matches it. -/
theorem unknown_fact_no_step (target : Pattern) : ¬ Step base applyLanguage unknownFact target :=
  not_step_of_matchPatternForRule_eq_nil (by decide +kernel)

/-- **Negative, a universal premise whose body fails at one element.**  The
body fails at `c`, so the instance takes no step. -/
theorem unknown_premise_no_step (target : Pattern) : ¬ Step base applyLanguage unknownSource target := by
  have read : ∀ rule ∈ applyLanguage.rewrites, ∀ initial ∈ matchPatternForRule applyLanguage rule unknownSource,
      rule.premises = [.forAll "B" "element" (.congruence
        (.apply "HasFact" [.apply "FactStore" [.fvar "known"], .fvar "element"]) (.apply "FactPresent" []))] ∧
      initial.lookup "B" = some (.collection .vec [.fvar "f", .fvar "c"] none) ∧
      applyBindings (bindParameter initial "element" (.fvar "c"))
        (.apply "HasFact" [.apply "FactStore" [.fvar "known"], .fvar "element"]) = unknownFact := by
    decide +kernel
  rintro ⟨_, step⟩
  cases step with
  | rule member matched premises _ =>
      obtain ⟨shape, collection, instantiated⟩ := read _ member _ matched
      rw [shape] at premises
      cases premises with
      | cons first _ =>
          cases first with
          | forAll found bodies =>
              rw [collection, Option.some.injEq, Pattern.collection.injEq] at found
              obtain ⟨-, rfl, -⟩ := found
              obtain ⟨_, body⟩ := forAllAt_iff.mp bodies (.fvar "c") (by simp)
              cases body with
              | congruence inner _ _ =>
                  rw [instantiated] at inner
                  exact unknown_fact_no_step _ ⟨_, inner⟩

open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Inputs stepEndpoints) in
/-- The second member requires a child at the very same store. No
choice of input bindings can change its already supplied argument. -/
theorem unknown_premise_no_reference_step (target : Pattern) :
    ¬ Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step RelationEnv.empty applyLanguage unknownSource target := by
  let src := Pattern.apply "HasFact" [.apply "FactStore" [.fvar "known"], .fvar "element"]
  let body := Premise.congruence src (.apply "FactPresent" [])
  let mode := Inputs.schematic
  have read : ∀ r ∈ applyLanguage.rewrites, ∀ bs ∈ mode.matchLeft r unknownSource,
      r.premises = [.forAll "B" "element" body] ∧
      bs.lookup "B" = some (.collection .vec [.fvar "f", .fvar "c"] none) ∧
      let localFrame := mode.localSites (mode.start r) "B" "element" body
      let inputs := bindParameter bs "element" (.fvar "c")
      Inputs.missing inputs src = [] ∧ mode.send localFrame inputs
        (mode.level localFrame body) src = some unknownFact := by decide +kernel
  have absent : ∀ r ∈ applyLanguage.rewrites, mode.matchLeft r unknownFact = [] := by decide +kernel
  rintro ⟨_,root⟩
  cases root with
  | rule found matched premises _ =>
    obtain ⟨shape,members,complete,issued⟩ := read _ (List.mem_of_getElem? found) _ matched
    rw [shape] at premises
    cases premises with
    | cons every _ =>
      cases every with
      | base check => cases check
      | step ends => cases ends
      | forAll collection bodies =>
        rw [members,Option.some.injEq,Pattern.collection.injEq] at collection
        obtain ⟨_,rfl,_⟩ := collection
        cases bodies with
        | cons _ rest =>
          cases rest with
          | cons missing _ =>
            unfold body at missing
            cases missing with
            | base check => cases check
            | step ends built child _ _ =>
              cases Option.some.inj ends
              rw [Inputs.request?, Inputs.enter?,complete] at built
              dsimp only [Inputs.additions,List.mapM_nil,Option.bind_eq_bind,Option.bind_some,mergeBindings,List.foldlM_nil,Option.pure_def] at built
              have same := Option.some.inj (issued.symm.trans built)
              subst_vars
              cases child with
              | rule chosen hit _ _ =>
                rw [absent _ (List.mem_of_getElem? chosen)] at hit
                cases hit

end Mettapedia.GSLT.LanguageDef.SortedRewritingModuleControls
