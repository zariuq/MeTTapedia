module

public import Mettapedia.GSLT.Compilation.EvaluationMixedTraversal
public import Mettapedia.GSLT.Compilation.EvaluationMixedPorts
public import Mettapedia.GSLT.Compilation.EvaluationBindingSourcePreservation
public import Mettapedia.GSLT.Compilation.EvaluationRealizationMust

import all Mettapedia.GSLT.Compilation.EvaluationMixedTraversal
import all Mettapedia.GSLT.Compilation.EvaluationMixedPorts
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourcePreservation
import all Mettapedia.GSLT.Compilation.EvaluationRealizationMust
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Source-directed realization through a read evaluator with open binder fields

All admission tests below inspect the guest signature, guest rules and strategy.
In particular, checking the result of a contraction is done at its actual
guest sort, including when a pending frame expects a different sort.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open ReferenceStep (Step)
open Control.AuthoredEvaluation (Machine SourceStep)
open StrictExecution (initial Local)
open BindingExecution (Object)
open SortedExecution (Typed wire rendering)

/-- Guest rules must preserve each sort which can occur at the focus. -/
def mixedRunCheck (l : LanguageDef) (s : Control.AuthoredEvaluation.Spec) : Bool :=
  mixedContractionCheck l s && l.terms.all (fun g => subjectReductionCheck l (.base g.category))

theorem run_source {m : Machine} (check : mixedRunCheck m.language m.spec = true) :
    MixedSource m.language m.spec :=
  (mixedSourceCheck_iff ..).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).1

theorem contracts {m : Machine} (check : mixedRunCheck m.language m.spec = true)
    {c : Code} (em : emit m = .ok c) {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e)
    (env targetEnv : Engine.RelationEnv) :
    SortedExecution.ContractionLaw m (layout m.language) e.language.eraseBinderMetadata env targetEnv := by
  obtain ⟨c',e',em',read',law⟩ := installed_contractions (Bool.and_eq_true_iff.mp check).1
  obtain rfl : c' = c := Except.ok.inj (em'.symm.trans em)
  obtain rfl : e' = e := Except.ok.inj (read'.symm.trans read)
  exact fun g mem _ => law g mem env targetEnv

/-- Single-step realization with the full typed pending stack. The emitted
entry is the output of the public reader on these very source rules. -/
def mixed_realization {m : Machine} (check : mixedRunCheck m.language m.spec = true)
    {c : Code} (em : emit m = .ok c) {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e)
    {root : String} (decl : root ∈ m.language.typeNames) (env targetEnv : Engine.RelationEnv) :
    StrictExecution.Realization m (layout m.language) e.language.eraseBinderMetadata root env targetEnv (rendering m _ root) := by
  have traversal := emitted_traversal (run_source check) em read decl
  apply SortedExecution.realization_of_laws traversal (mixed_finished_checked (run_source check) em read root)
    env targetEnv (contracts check em read env targetEnv)
  intro s t ty typed move
  obtain ⟨g,found,cat,_,_,_⟩ := BindingExecution.object_head (fun g h _ => traversal.head g h) typed
  have tests := (Bool.and_eq_true_iff.mp check).2
  exact reference_preserves (cat ▸ List.all_eq_true.mp tests g found) env typed move

/-- A check on the source provides the actual code and entry, and characterizes
all their intermediate states, successful values and inevitable observations. -/
theorem mixed_runs {m : Machine} (check : mixedRunCheck m.language m.spec = true) :
    let n := layout m.language
    ∃ c e, emit m = .ok c ∧ ModuleProgram.read [] c.module_ = .ok e ∧
      ∀ root ∈ m.language.typeNames, ∀ (env targetEnv : Engine.RelationEnv) (s : Pattern), Object m.language root s →
        (∀ w, Relation.ReflTransGen (Step targetEnv e.language.eraseBinderMetadata) (load n root s) w ↔
          ∃ node, Relation.ReflTransGen (Local m env) (initial m s) node ∧ Typed m root node ∧ w = wire m n root node) ∧
        (∀ v, Relation.ReflTransGen (Step targetEnv e.language.eraseBinderMetadata) (load n root s) (value n root v) ↔
          Relation.ReflTransGen (SourceStep env m.language m.spec) s v ∧ m.spec.declaration.isValue v = true) ∧
        (∀ P : Pattern → Prop,
          InevitableObservation.Inevitable (SourceStep env m.language m.spec) (fun v => m.spec.declaration.isValue v = true ∧ P v) s ↔
          InevitableObservation.Inevitable (Step targetEnv e.language.eraseBinderMetadata)
            (fun w => ∃ v, w = value n root v ∧ P v) (load n root s)) := by
  obtain ⟨c,e,em,read⟩ := always_reads_checked ((mixedSourceCheck_iff ..).mpr (run_source check))
  refine ⟨c,e,em,read,?_⟩
  intro root decl env targetEnv s good
  let run := mixed_realization check em read decl env targetEnv
  have initialOK : run.Invariant (initial m s) := ⟨trivial,good⟩
  exact ⟨run.reaches_iff initialOK,run.value_iff initialOK,fun P => run.must_value P s initialOK⟩

#print axioms mixed_runs
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

end
