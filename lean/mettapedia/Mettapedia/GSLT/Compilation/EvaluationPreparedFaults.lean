module

public import Mettapedia.GSLT.Compilation.EvaluationStackDecoder
public import Mettapedia.GSLT.Compilation.EvaluationFaultReadback
public import Mettapedia.GSLT.Compilation.EvaluationSortedQueries
public import Mettapedia.GSLT.Compilation.EvaluationBindingQueries
import all Mettapedia.GSLT.Compilation.EvaluationRefocusingKernel

/-! # Closed typed evaluator outcomes read at the generated presentation -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Report SourceStep sourceReport)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open StrictExecution (initial)
open private preserves_path from Mettapedia.GSLT.Compilation.EvaluationRefocusingKernel
open StrictExecution.Faults (terminalAt)
variable {lib : ModuleProgram.Library} {source : Module} {text sort : String} {supply : List String} {policy : ApplicationPolicy}

/-- The actual target query for a given well-sorted endpoint and its decoded
terminal report. A finite path must follow one semantic node history. -/
theorem StrictExecution.Faults.queried {m : Control.AuthoredEvaluation.Machine} (out : DerivedEvaluator.Output)
    {root : String} {env targetEnv : RelationEnv} {view : StrictExecution.Rendering m out.code.layout root}
    (sys : StrictExecution.Realization m out.code.layout out.entry.language.eraseBinderMetadata root env targetEnv view)
    (decode : Pattern → Option Pattern) (reads : ∀ q : StrictExecution.Node m, decode (view.wire q) = some (StrictExecution.Node.readback m q))
    (provider : out.Provider targetEnv) (free : out.entry.language.eraseBinderMetadata.isEquationFree = true)
    (bound : List Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ LanguageDef.SortedRewriting.collectionFreeContexts LanguageDef.WellSorted.FreeTypeContext.empty)
    (start endpoint : Pattern) (inv : sys.Invariant (initial m start))
    (initially : LanguageDef.WellSorted.OpenPatternWellSorted out.entry.language.eraseBinderMetadata LanguageDef.WellSorted.FreeTypeContext.empty
      bound (.base out.code.sort) (load out.code.layout root start))
    (typed : LanguageDef.WellSorted.OpenPatternWellSorted out.entry.language.eraseBinderMetadata LanguageDef.WellSorted.FreeTypeContext.empty
      bound (.base out.code.sort) endpoint) (r : Report) :
    ((∃ depth fuel, out.target.reach targetEnv bound (load out.code.layout root start) endpoint fuel depth = .yes) ∧
      terminalAt out.code.layout root decode (Step targetEnv out.entry.language.eraseBinderMetadata) endpoint r) ↔
    ∃ q, Relation.ReflTransGen (StrictExecution.Local m env) (initial m start) q ∧ endpoint = view.wire q ∧
      StrictExecution.Faults.report m env q = some r := by
  have actual := (DerivedEvaluator.equationFree_reach_exact out targetEnv provider free bound legal ⟨_,initially⟩ ⟨_,typed⟩).1
  constructor
  · rintro ⟨reached,terminal⟩
    obtain ⟨q,path,valid,rfl⟩ := (sys.reaches_iff inv endpoint).mp (actual.mp reached)
    exact ⟨q,path,rfl,(StrictExecution.Faults.terminal_reading sys decode reads q valid r).mp terminal⟩
  · rintro ⟨q,path,rfl,observed⟩
    have valid := preserves_path sys inv path
    exact ⟨actual.mpr ((sys.reaches_iff inv _).mpr ⟨q,path,valid,rfl⟩),
      (StrictExecution.Faults.terminal_reading sys decode reads q valid r).mpr observed⟩

namespace SortedExecution.Prepared

theorem reports_iff (p : SortedExecution.Prepared lib source text sort supply policy) (env targetEnv : RelationEnv)
    (rows : p.guest.SortedRows env) (start : Pattern) (good : BindingExecution.Object p.machine.language sort start) (r : Report) :
    let target := Step targetEnv p.out.entry.language.eraseBinderMetadata
    let n := p.out.code.layout
    (∃ w, Relation.ReflTransGen target (load n sort start) w ∧ terminalAt n sort (StackDecoder.read n p.machine.spec sort) target w r) ↔
    ∃ t, Relation.ReflTransGen (SourceStep env p.machine.language p.machine.spec) start t ∧ sourceReport env p.machine.language p.machine.spec t = some r := by
  let sys := realization p.read p.same p.sorted p.rows env targetEnv rows
  exact StrictExecution.Faults.reachable_report sys _ (StackDecoder.sorted p.machine p.out.code.layout sort) start (show sys.Invariant _ from ⟨trivial,good⟩) r
end SortedExecution.Prepared

namespace BindingExecution.Prepared

theorem reports_iff (p : BindingExecution.Prepared lib source text sort supply policy) (env targetEnv : RelationEnv)
    (rows : p.guest.entry.SortedRows env) (start : Pattern) (good : BindingExecution.Object p.machine.language sort start) (r : Report) :
    let target := Step targetEnv p.out.entry.language.eraseBinderMetadata
    let n := p.out.code.layout
    (∃ w, Relation.ReflTransGen target (load n sort start) w ∧ terminalAt n sort (StackDecoder.read n p.machine.spec sort) target w r) ↔
    ∃ t, Relation.ReflTransGen (SourceStep env p.machine.language p.machine.spec) start t ∧ sourceReport env p.machine.language p.machine.spec t = some r := by
  let sys := realization p.checkedGuest p.same p.rows env targetEnv rows
  exact StrictExecution.Faults.reachable_report sys _ (StackDecoder.uniform p.machine p.out.code.layout sort) start (show sys.Invariant _ from ⟨trivial,good⟩) r
end BindingExecution.Prepared
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
