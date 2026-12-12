module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordNativeAdequacy
public import Mettapedia.GSLT.Control.LocalStrategyBudgetDeterminacy

/-! # Uniqueness of a publication across the entire raw run

All finite-round observations of one well-shaped input and beta allowance
agree on the verdict, its physical payload and its complete receipt. A
runner seeing a result early may therefore return it before saturation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Control.Sestoft (Term)
open SestoftAgreement (recorded)
open SetExecution (rounds consequence)
open Payload (publicObject)
open PortRules (cells)
open Publication (form)
open NativeControl (doneRow)
variable {lib : ModuleProgram.Library} {doc : LanguageDef.ModuleSource.Document} {mode : Control.Sestoft.Reading}
variable {name text : String} {image : Frames.CheckedReading mode text}
variable (verified : Frames.verifyReading lib doc mode name text = .ok image)
include verified

def observation (pending : Bool) (value history : Atom) :=
  if pending then form "w-pending" [value,history] else doneRow value history

private def publicResult : Control.LocalStrategy.Budget.Result Pattern Witness → Bool × Atom
  | .answer v => (false,publicObject v)
  | .pending t _ => (true,publicObject t)

private theorem source_result {start budget pending value history j} (well : Term image.functionLast start)
    (seen : observation pending value history ∈ rounds (consequence (code := image.installed.rows)) {startRow mode.key start budget} j) :
    ∃ r w events, Control.LocalStrategy.Budget.Run image.source.program.interface budget (.search (.eval (kind := mode.key) start .nil)) w r ∧
      w.mapM (recorded image.functionLast) = some events ∧ (pending,value) = publicResult r ∧ history = cells events.reverse := by
  cases pending with
  | false =>
    obtain ⟨w,v,events,derived,enough,rfl,trace,rfl⟩ := (done_iff verified well budget value history).mp ⟨j,seen⟩
    exact ⟨_,w,events,(SetExecution.budget_answer image well budget w v).mpr ⟨derived,enough⟩,trace,rfl,rfl⟩
  | true =>
    obtain ⟨w,t,e,events,cut,rfl,_,trace,rfl⟩ := (pending_iff verified well budget value history).mp ⟨j,seen⟩
    exact ⟨_,w,events,cut,trace,rfl,rfl⟩

/-- Two publications from the same public load must agree, even when they
are observed at different physical rounds. -/
theorem unique_publication {start budget j k b c v u hist log} (well : Term image.functionLast start)
    (one : observation b v hist ∈ rounds (consequence (code := image.installed.rows)) {startRow mode.key start budget} j)
    (other : observation c u log ∈ rounds (consequence (code := image.installed.rows)) {startRow mode.key start budget} k) :
    b = c ∧ v = u ∧ hist = log := by
  obtain ⟨r,w,events,first,actual,view,rfl⟩ := source_result verified well one
  obtain ⟨r',w',events',second,actual',view',rfl⟩ := source_result verified well other
  have single (t : Pattern) : (image.source.program.interface.roots t).length ≤ 1 := by
    rw [image.source.laws.scan,Beta.contractum]; split <;> simp
  obtain ⟨rfl,rfl⟩ := Control.LocalStrategy.Budget.unique_loaded single first second
  obtain rfl := Option.some.inj (actual.symm.trans actual')
  exact ⟨(Prod.mk.inj (view.trans view'.symm)).1,(Prod.mk.inj (view.trans view'.symm)).2,rfl⟩

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Readback
