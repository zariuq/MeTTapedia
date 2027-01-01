module

public import Mettapedia.GSLT.Compilation.IndexedQueryWitnesses
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
-- kernel decide of the authored-evaluation reader and Except comparison reach these upstream bodies (same set as EvaluationCaptureAdmission)
import all Init.Data.Iterators.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Data.String.Bootstrap
import all Init.Data.String.Defs
import all Init.Data.String.FindPos
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.WFExtrinsicFix
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Iterate
import all Batteries.Data.Except

/-! # One rule, two bindings, three occurrences

The provider offers Blue, Red and Blue in that order. The first rule forgets
its premise's output, and the second returns it. A raw, untagged endpoint
set for the first rule contains just one answer.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
namespace Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (stepsAt Witness)
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Mettapedia.GSLT.Control.QueryOccurrences
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations RelationStep)
open scoped LanguageDef.ModuleSource.ComputedViews

section
open scoped LanguageDef.ModuleSource.Commands

#module_file "../../../../../metta/gslt/examples/evaluation/PaintSamples.module"
end

protected def lang : LanguageDef.Source := module_language_view% PaintSamples.language.toOption
open Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls (lang)
theorem reads : PaintSamples.language.toOption = some lang := by decide +kernel

protected def node (s : String) : Pattern := .apply s []
open Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls (node)
protected def facts : List Fact := ["Blue","Red","Blue"].map fun c => ⟨"sample",[node c]⟩
open Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls (facts)
protected def observedBinding : Witness → Option Pattern
  | .rule 0 [] [.base b] => b.lookup "c"
  | _ => none
open Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls (observedBinding)

theorem actual_witnesses :
    (stepsAt (provider facts) lang 1 (node "Start")).map (fun entry => (observedBinding entry.1,entry.2)) =
      [(some (node "Blue"),node "Answer"),(some (node "Red"),node "Answer"),(some (node "Blue"),node "Answer")] := by
  decide +kernel

protected def text := "(evaluation (values \"Answer\" \"Swatch\"))"
open Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls (text)
protected def model : Machine := ⟨lang,⟨["Answer","Swatch"],[]⟩,
  ⟨by decide +kernel,(issues_iff ..).mp (by decide +kernel),by decide +kernel,by
    intro r hr p hp
    have quiet : lang.rewrites.all (fun r => r.premises.all (fun p => !(LanguageClasses.asksStep p))) = true := by decide +kernel
    simpa using List.all_eq_true.mp (List.all_eq_true.mp quiet r hr) p hp⟩⟩
open Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls (model)

private theorem selected : deriveModule [] PaintSamples.module text = .ok model := by
  apply (deriveModule_iff ..).mpr
  constructor
  · change LanguageDef.ModuleSource.elaborate [] PaintSamples.module = .ok lang
    have h := reads
    change (LanguageDef.ModuleSource.elaborate [] PaintSamples.module).toOption = some lang at h
    cases read : LanguageDef.ModuleSource.elaborate [] PaintSamples.module with
    | error err => rw [read] at h; contradiction
    | ok L => exact congrArg Except.ok (Option.some.inj (by simpa only [read,Except.toOption] using h))
  · exact (read_iff ..).mp (by decide_cbv)

protected def ask (q : AnswerDemand) (n : Nat) (head : String) :=
  (askModuleAnswers [] PaintSamples.module text (provider facts) q Report.value? n (node head)).toOption
open Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls (ask)

theorem answered :
    ask .first 1 "Start" = some ⟨[],.pending⟩ ∧
    ask .first 2 "Start" = some ⟨[node "Answer"],.satisfied⟩ ∧
    ask (.take 2) 2 "Start" = some ⟨[node "Answer",node "Answer"],.satisfied⟩ ∧
    ask .all 2 "Start" = some ⟨[node "Answer",node "Answer",node "Answer"],.exhausted⟩ ∧
    ask .all 2 "Choose" = some ⟨["Blue","Red","Blue"].map (fun c => .apply "Swatch" [node c]),.exhausted⟩ := by
  simp only [ask,askModuleAnswers,selected,Except.toOption,askAnswers_source]
  decide +kernel

protected def erase : RewriteRule where
  name := "Erase"
  typeContext := [("c",.base "Color")]
  premises := [.relationQuery "sample" [.fvar "c"]]
  left := node "Start"
  right := node "Answer"
open Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls (erase)
protected def qs : List Call := [("sample",[.fvar "c"])]
open Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls (qs)
protected def code := (IndexedQueryCompiler.compile erase.left erase.right qs).get (by decide +kernel)

theorem actual_rule : lang.rewrites[0]? = some erase := by decide +kernel

private theorem supported : IndexedQueryWitnesses.Supported erase qs := by
  refine ⟨.constructor _ [] (by simp),.constructor _ [] (by simp),?_,rfl,rfl,?_⟩
  · intro q h p hp
    obtain rfl := List.mem_singleton.mp h
    obtain rfl := List.mem_singleton.mp hp
    exact .metavariable _
  · intro q h; obtain rfl := List.mem_singleton.mp h; decide

/-- Independently stated complete Transform edge inventory for the real
first rule. The physical result carries three ordinals even though its
visible answer is constant. -/
theorem physical_edges (R : Relations) (origin : Expr) (ids : List Nat) (target : Pattern) :
    (∃ after, RelationStep R (IndexedFactFirings.emit 0 IndexedQueryWitnessControls.code.origin IndexedQueryWitnessControls.code.input IndexedQueryWitnessControls.code.output IndexedQueryWitnessControls.code.reads)
       (IndexedFactFirings.bag origin (RootRewritesOnTheStep.encode (node "Start")) facts) after ∧
       IndexedFactFirings.edge 0 (IndexedFactFirings.rowList (ids.map RootRewritesOnTheStep.numeral)) origin
         (RootRewritesOnTheStep.encode target) ∈ after) ↔
      (ids,target) ∈ [([0],node "Answer"),([1],node "Answer"),([2],node "Answer")] := by
  have data : ∀ f ∈ facts, Uniform.OrderedMatching.isDataList f.2 = true := by decide +kernel
  have ok : IndexedQueryCompiler.compile erase.left erase.right qs = some IndexedQueryWitnessControls.code := (Option.some_get _).symm
  have concrete : [([0],node "Answer"),([1],node "Answer"),([2],node "Answer")] =
      IndexedQueryWitnesses.outputs facts erase qs (node "Start") := by decide +kernel
  exact (((IndexedQueryWitnesses.replay_iff data supported ok R 0 origin (node "Start") (by decide) _).mp concrete).2 (ids,target)).symm

end Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls
