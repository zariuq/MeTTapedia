module

public import Mettapedia.GSLT.Compilation.EvaluationStrictProgress
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand

/-! # Closed public queries and fair source answer membership

The same closed request can be asked of the published Transform program
or of the independently derived fair answer machine. A value may already
be observable while exhaustive enumeration is pending.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep Report askAnswers_query eventually_reports
  sourceResult_eq sourceReport)
open Mettapedia.GSLT.Control.FairOccurrenceEnumeration (AtDepth)
open LanguageDef.WellSorted (checkOpenPatternWellSorted checkOpenPatternWellSorted_sound FreeTypeContext)

def closedQuery (out : DerivedEvaluator.Output) (m : Machine) (sort : String) (start goal : Pattern) : Bool :=
  let target := out.entry.language.eraseBinderMetadata
  let typed := checkOpenPatternWellSorted target FreeTypeContext.empty [] (.base out.code.sort)
  check m out.code.layout target sort && target.isEquationFree && RootExecution.ranked
    (RootExecution.alphabet m.language sort) false start && typed (load out.code.layout sort start) &&
    typed (value out.code.layout sort goal)

/-- For an empty target relation environment, a user can discharge all
semantic preconditions of the value query by this single computable check. -/
theorem closed_value_iff (out : DerivedEvaluator.Output) (m : Machine) (sort : String) (start goal : Pattern)
    (accepted : closedQuery out m sort start goal = true) (env : RelationEnv) :
    let source := Relation.ReflTransGen (SourceStep env m.language m.spec) start goal ∧ m.spec.declaration.isValue goal = true
    ((∃ depth fuel, out.target.reach RelationEnv.empty [] (load out.code.layout sort start)
      (value out.code.layout sort goal) fuel depth = .yes) ↔ source) ∧
    (∀ fuel depth, out.target.reach RelationEnv.empty [] (load out.code.layout sort start)
      (value out.code.layout sort goal) fuel depth = .no → ¬ source) := by
  simp only [closedQuery,Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨⟨checks,free⟩,tree⟩,initial⟩,end_⟩ := accepted
  have provider : out.Provider RelationEnv.empty := by
    refine fun _ => ⟨?_,Uniform.EquationRules.Controls.empty_dataRows _⟩
    intro rel asked row tys signature member
    cases member
  exact public_value_iff out m sort checks env RelationEnv.empty provider free []
    (fun _ => LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty) start goal tree
    (checkOpenPatternWellSorted_sound initial) (checkOpenPatternWellSorted_sound end_)

private theorem depth_iff {S : Type} (R : S → S → Prop) (s t : S) :
    (∃ n, AtDepth R [s] n t) ↔ Relation.ReflTransGen R s t := by
  constructor
  · rintro ⟨n,path⟩
    induction path with
    | root initial => obtain rfl := List.mem_singleton.mp initial; exact .refl
    | advance _ one ih => exact ih.tail one
  · intro path
    induction path with
    | refl => exact ⟨0,.root List.mem_cons_self⟩
    | tail _ one ih => obtain ⟨n,path⟩ := ih; exact ⟨n+1,.advance path one⟩

private theorem value_report (m : Machine) (env : RelationEnv) (s v : Pattern) :
    m.sourceResult env s = some (.value v) ↔ s = v ∧ m.spec.declaration.isValue s = true := by
  rw [sourceResult_eq]
  by_cases val : m.spec.declaration.isValue s = true
  · simp [sourceReport,Declaration.decompose,val]
  · have no : m.spec.declaration.isValue s = false := Bool.eq_false_iff.mpr val
    have cannot (v' : m.spec.declaration.signature.Value ()) : m.spec.declaration.decompose () s ≠ .value v' := by
      intro eq
      have impossible := (Declaration.decompose_nonvalue (d := m.spec.declaration) (k := ()) no).symm.trans eq
      cases h : m.spec.declaration.focusOf () s no <;> rw [h] at impossible <;> cases impossible
    unfold sourceReport
    cases dec : m.spec.declaration.decompose () s with
    | value v' => exact (cannot v' dec).elim
    | blocked ctx term => simp [val]
    | redex ctx r => split <;> simp [val]; contradiction

/-- This source-side fact applies to every admitted strategy, including
ones that are not in the strict single-sort compilation profile. -/
theorem fair_value_iff (m : Machine) (env : RelationEnv) (start goal : Pattern) :
    (∃ rounds, goal ∈ (m.askAnswers env .all Report.value? rounds start).answers) ↔
      Relation.ReflTransGen (SourceStep env m.language m.spec) start goal ∧ m.spec.declaration.isValue goal = true := by
  have picks (n : Nat) : goal ∈ (m.askAnswers env .all Report.value? n start).answers ↔
      Report.value goal ∈ (m.query env n start).reports := by
    rw [askAnswers_query]
    change goal ∈ (m.query env n start).reports.filterMap Report.value? ↔ _
    constructor
    · intro seen
      obtain ⟨rep,inside,read⟩ := List.mem_filterMap.mp seen
      cases rep with
      | value t => obtain rfl := Option.some.inj read; exact inside
      | blocked | unmatched => cases read
    · intro hit
      exact List.mem_filterMap.mpr ⟨.value goal,hit,rfl⟩
  rw [exists_congr picks,eventually_reports]
  constructor
  · rintro ⟨n,t,path,read⟩
    obtain ⟨rfl,valued⟩ := (value_report m env t goal).mp read
    exact ⟨(depth_iff _ _ _).mp ⟨n,path⟩,valued⟩
  · rintro ⟨path,valued⟩
    obtain ⟨n,stepped⟩ := (depth_iff _ _ _).mpr path
    exact ⟨n,goal,stepped,(value_report m env goal goal).mpr ⟨rfl,valued⟩⟩

/-- The actual public answers agree on membership. Neither the order nor
the number of witnesses is recoverable from the target reachability verdict. -/
theorem closed_answers_iff (out : DerivedEvaluator.Output) (m : Machine) (sort : String) (start goal : Pattern)
    (accepted : closedQuery out m sort start goal = true) (env : RelationEnv) :
    let seen := ∃ rounds, goal ∈ (m.askAnswers env .all Report.value? rounds start).answers
    ((∃ depth fuel, out.target.reach RelationEnv.empty [] (load out.code.layout sort start)
      (value out.code.layout sort goal) fuel depth = .yes) ↔ seen) ∧
    (∀ fuel depth, out.target.reach RelationEnv.empty [] (load out.code.layout sort start)
      (value out.code.layout sort goal) fuel depth = .no → ¬ seen) := by
  have target := closed_value_iff out m sort start goal accepted env
  have source := fair_value_iff m env start goal
  exact ⟨target.1.trans source.symm,fun fuel depth no seen => target.2 fuel depth no (source.mp seen)⟩

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
