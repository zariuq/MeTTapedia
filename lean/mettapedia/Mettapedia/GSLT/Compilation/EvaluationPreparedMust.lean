module

public import Mettapedia.GSLT.Compilation.EvaluationRealizationMust
public import Mettapedia.GSLT.Compilation.EvaluationSortedQueries
public import Mettapedia.GSLT.Compilation.EvaluationBindingQueries
import all Mettapedia.GSLT.Compilation.EvaluationRootMust

/-! # Universal value queries for checked typed evaluator profiles -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.InevitableObservation (Inevitable)
open Mettapedia.GSLT.Control.AuthoredEvaluation (SourceStep)
open LanguageDef.ModuleSource (Module ApplicationPolicy)

open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine sourceReport)
open Mettapedia.GSLT.Control.AuthoredEvaluation.Must (query query_decided source_iff)
open RootExecution (valueReport)
open private published_value from Mettapedia.GSLT.Compilation.EvaluationRootMust

/-- A completed result of the finite settled explorer certifies a verdict
on the actual generated state graph in any realization. -/
theorem StrictExecution.Realization.decided {m : Machine} {layout : Layout} {l : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source}
    {sort : String} {env targetEnv : RelationEnv} {view : StrictExecution.Rendering m layout sort}
    (sys : StrictExecution.Realization m layout l sort env targetEnv view) (accept : Pattern → Bool) (start : Pattern)
    (inv : sys.Invariant (StrictExecution.initial m start)) (rounds : Nat)
    (finished : query m env (valueReport accept) rounds start ≠ .pending) :
    query m env (valueReport accept) rounds start = .yes ↔ Inevitable (Step targetEnv l)
      (fun w => ∃ v, w = value layout sort v ∧ accept v = true) (load layout sort start) := by
  have actual := (query_decided m env (valueReport accept) start rounds finished).trans (source_iff ..)
  have pred : (fun x => (sourceReport env m.language m.spec x).any (valueReport accept) = true) =
      (fun x => m.spec.declaration.isValue x = true ∧ accept x = true) := funext fun x => propext (published_value ..)
  rw [pred] at actual
  exact actual.trans (sys.must_value (fun x => accept x = true) start inv)

variable {lib : ModuleProgram.Library} {source : Module} {text sort : String} {supply : List String} {policy : ApplicationPolicy}

namespace SortedExecution.Prepared
/-- Suspended operands can have different sorts. The published value has the root sort. -/
theorem must_value (p : SortedExecution.Prepared lib source text sort supply policy) (env targetEnv : RelationEnv)
    (rows : p.guest.SortedRows env) (P : Pattern → Prop) (start : Pattern) (well : BindingExecution.Object p.machine.language sort start) :
    Inevitable (SourceStep env p.machine.language p.machine.spec) (fun v => p.machine.spec.declaration.isValue v = true ∧ P v) start ↔
    Inevitable (Step targetEnv p.out.entry.language.eraseBinderMetadata) (fun w => ∃ v, w = value p.out.code.layout sort v ∧ P v)
      (load p.out.code.layout sort start) := by
  let sys := SortedExecution.realization p.read p.same p.sorted p.rows env targetEnv rows
  exact sys.must_value P start (show sys.Invariant _ from ⟨trivial,well⟩)
end SortedExecution.Prepared

namespace BindingExecution.Prepared
/-- The uniform rendering for the binding profile retains its original scoped terms. -/
theorem must_value (p : BindingExecution.Prepared lib source text sort supply policy) (env targetEnv : RelationEnv)
    (rows : p.guest.entry.SortedRows env) (P : Pattern → Prop) (start : Pattern) (well : BindingExecution.Object p.machine.language sort start) :
    Inevitable (SourceStep env p.machine.language p.machine.spec) (fun v => p.machine.spec.declaration.isValue v = true ∧ P v) start ↔
    Inevitable (Step targetEnv p.out.entry.language.eraseBinderMetadata) (fun w => ∃ v, w = value p.out.code.layout sort v ∧ P v)
      (load p.out.code.layout sort start) := by
  let sys := BindingExecution.realization p.checkedGuest p.same p.rows env targetEnv rows
  exact sys.must_value P start (show sys.Invariant _ from ⟨trivial,well⟩)
end BindingExecution.Prepared
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
