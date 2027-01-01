module

public import Mettapedia.OSLF.MeTTaIL.LinearCongruence

public import Mettapedia.GSLT.Compilation.EvaluationRealizationMust
import all Mettapedia.GSLT.Compilation.EvaluationRefocusingKernel

/-! # Terminal outcomes of a qualified evaluator

A scan is active, a finished node is a value, and a contraction node is
terminal precisely when its redex has no contraction. The latter reports
the entire plugged guest term. A blocked traversal cannot arise from an
invariant loaded state because each reachable scan has a represented move.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep Report sourceReport sourceResult_eq)
open Mettapedia.Machines.Refocusing (BranchingStrategy Decomposition)
open private settled located search_walk read_path preserves_path from Mettapedia.GSLT.Compilation.EvaluationRefocusingKernel

namespace Faults
variable {m : Machine} {layout : Layout} {l : LanguageDef.Source} {sort : String} {env targetEnv : RelationEnv}
variable {view : Rendering m layout sort} (run : Realization m layout l sort env targetEnv view)

/-- The scan can be partway through the source decomposition. It does not publish a result then. -/
def report (m : Machine) (env : RelationEnv) : Node m → Option Report
  | .scanning _ => none
  | .done v => some (.value v.1)
  | .ready ctx r => if ((m.strategy env).contract r).isEmpty then some (.unmatched (ctx.plug r.1)) else none

private theorem at_redex {i : (Sig m).Kind} (ctx : Frames m i) (r : (Sig m).Redex i) :
    sourceReport env m.language m.spec (ctx.plug r.1) = report m env (.ready ctx r) := by
  have atRedex := (m.spec.declaration.unique m.admitted.strategy.wellFormed ()).redex ctx r
  change m.spec.declaration.decompose () (ctx.plug r.1) = .redex ctx r at atRedex
  refine (sourceResult_eq m env (ctx.plug r.1)).symm.trans ?_
  unfold Control.AuthoredEvaluation.Machine.sourceResult
  simp only [BranchingStrategy.sourceOutcome,atRedex]
  cases h : ((m.strategy env).contract r).isEmpty <;> simp [h,report]
  rfl

private theorem at_value (v : (Sig m).Value ()) :
    sourceReport env m.language m.spec v.1 = some (.value v.1) := by
  simp [sourceReport,Declaration.decompose,v.2]

private theorem dead_ready {i : (Sig m).Kind} (ctx : Frames m i) (r : (Sig m).Redex i) :
    (¬ ∃ q, Local m env (.ready ctx r) q) ↔ ((m.strategy env).contract r).isEmpty = true := by
  rw [List.isEmpty_iff]
  constructor
  · intro terminal
    exact List.eq_nil_iff_forall_not_mem.mpr fun _ valid => terminal ⟨_,.contract valid⟩
  · rintro emp ⟨q,move⟩
    cases move with
    | contract chosen => rw [emp] at chosen; cases chosen

theorem terminal (q : Node m) (ok : run.Invariant q) :
    (¬ ∃ w, Step targetEnv l (view.wire q) w) ↔ (report m env q).isSome = true := by
  have reflects : (∃ w, Step targetEnv l (view.wire q) w) ↔ ∃ z, Local m env q z := by
    constructor
    · rintro ⟨w,step⟩
      obtain ⟨z,real,_⟩ := (run.steps _ ok w).mp step
      exact ⟨z,real⟩
    · rintro ⟨z,real⟩
      exact ⟨_,(run.steps _ ok _).mpr ⟨z,real,rfl⟩⟩
  rw [reflects]
  cases q with
  | scanning s => simp [run.scans _ ok,report]
  | ready ctx r => rw [dead_ready]; cases h : ((m.strategy env).contract r).isEmpty <;> simp [report,h]
  | done v => exact ⟨fun _ => rfl,fun _ ⟨_,move⟩ => by cases move⟩

private theorem is_source {q : Node m} {r : Report} (h : report m env q = some r) :
    sourceReport env m.language m.spec (Node.readback m q) = some r := by
  cases q with
  | scanning => contradiction
  | ready ctx red => exact (at_redex ctx red).trans h
  | done v => exact (at_value v).trans h

/-- Every finite source path refocuses to its decomposition. An unmatched
source redex and a published value have actual reachable physical nodes;
the blocked case has no realization from this input invariant. -/
theorem source_report (start : Pattern) (good : run.Invariant (initial m start)) (r : Report) :
    (∃ t, Relation.ReflTransGen (SourceStep env m.language m.spec) start t ∧ sourceReport env m.language m.spec t = some r) ↔
    ∃ q, Relation.ReflTransGen (Local m env) (initial m start) q ∧ report m env q = some r := by
  constructor
  · rintro ⟨t,path,observed⟩
    obtain ⟨i,ctx,term,atSource,valid,reached⟩ := located run good path
    have search := BranchingStrategy.refocusingComplete (strategy := m.strategy env)
      (m.spec.declaration.credits m.admitted.strategy.wellFormed) (m.spec.declaration.unique m.admitted.strategy.wellFormed ()) ctx term
    rw [atSource] at search
    have reconstructed := search.plug
    change (m.spec.declaration.decompose () t).plug = ctx.plug term at reconstructed
    rw [atSource] at reconstructed
    obtain ⟨p,settles,walk,inv⟩ := search_walk run search (p := .scanning (.eval term ctx)) rfl valid
    cases d : m.spec.declaration.decompose () t with
    | value v =>
      rw [d] at settles
      cases settles
      exact ⟨_,(reached.trans walk).tail (.halt v),by simpa only [sourceReport,d,report] using observed⟩
    | blocked ctx t => rw [d] at settles; contradiction
    | redex ctx red =>
      rw [d] at settles reconstructed
      cases settles
      change ctx.plug red.1 = t at reconstructed
      exact ⟨_,reached.trans walk,(at_redex ctx red).symm.trans (reconstructed ▸ observed)⟩
  · rintro ⟨q,path,observed⟩
    exact ⟨_,read_path path,is_source observed⟩

theorem no_blocked {start : Pattern} (good : run.Invariant (initial m start)) (t : Pattern)
    (reachable : Relation.ReflTransGen (SourceStep env m.language m.spec) start t) (u : Pattern) :
    sourceReport env m.language m.spec t ≠ some (.blocked u) := by
  intro blocked
  obtain ⟨q,_,h⟩ := (source_report run start good _).mp ⟨t,reachable,blocked⟩
  cases q with
  | scanning | done => simp [report] at h
  | ready ctx r => cases status : ((m.strategy env).contract r).isEmpty <;> simp [report,status] at h

/-- The payload test for a terminal wire; its complete stack is available to the decoder. -/
def payload (layout : Layout) (root : String) (decode : Pattern → Option Pattern) (w : Pattern) : Report → Prop
  | .value v => w = value layout root v
  | .unmatched t => (¬ ∃ v, w = value layout root v) ∧ decode w = some t
  | .blocked _ => False

/-- A terminal observation requires both the absence of an enabled transition and its payload. -/
def terminalAt (layout : Layout) (root : String) (decode : Pattern → Option Pattern) (step : Pattern → Pattern → Prop)
    (w : Pattern) (r : Report) : Prop := (¬ ∃ next, step w next) ∧ payload layout root decode w r

theorem terminal_reading (decode : Pattern → Option Pattern)
    (reads : ∀ q : Node m, decode (view.wire q) = some (Node.readback m q))
    (q : Node m) (ok : run.Invariant q) (r : Report) :
    terminalAt layout sort decode (Step targetEnv l) (view.wire q) r ↔ report m env q = some r := by
  unfold terminalAt payload
  rw [terminal run q ok]
  cases q with
  | scanning s => simp [report]
  | done v =>
    cases r with
    | value u => simp [report,view.finished,value]
    | blocked u => simp [report]
    | unmatched u => simp [report,view.finished]
  | ready ctx red =>
    have no (u : Pattern) : view.wire (.ready ctx red) ≠ value layout sort u := by
      intro eq
      obtain ⟨_,impossible,_⟩ := view.terminal _ _ eq.symm
      cases impossible
    cases r <;> cases empty : ((m.strategy env).contract red).isEmpty <;>
      simp [report,empty,no,reads,Node.readback]
    exact ⟨fun h => congrArg Report.unmatched (Option.some.inj h),fun h => congrArg some (Report.unmatched.inj h)⟩

/-- Finite terminal reports of the actual physical states are precisely the
finite reachable source reports. The initial value, whole stuck context,
and impossible blocked case use the same observation on both sides. -/
theorem reachable_report (decode : Pattern → Option Pattern)
    (reads : ∀ q : Node m, decode (view.wire q) = some (Node.readback m q))
    (start : Pattern) (good : run.Invariant (initial m start)) (r : Report) :
    (∃ w, Relation.ReflTransGen (Step targetEnv l) (load layout sort start) w ∧
      terminalAt layout sort decode (Step targetEnv l) w r) ↔
    ∃ t, Relation.ReflTransGen (SourceStep env m.language m.spec) start t ∧ sourceReport env m.language m.spec t = some r := by
  rw [source_report run start good r]
  constructor
  · rintro ⟨w,path,observation⟩
    obtain ⟨q,reach,valid,rfl⟩ := (run.reaches_iff good w).mp path
    exact ⟨q,reach,(terminal_reading run decode reads q valid r).mp observation⟩
  · rintro ⟨q,path,observed⟩
    have valid := preserves_path run good path
    refine ⟨view.wire q,(run.reaches_iff good _).mpr ⟨q,path,valid,rfl⟩,?_⟩
    exact (terminal_reading run decode reads q valid r).mpr observed

/-- Both the path and the absence of an outgoing transition require
agreement with the scoped reading. -/
theorem reachable_report_schematic (check : ReferenceStep.LinearCongruence.enabled l)
    (decode : Pattern → Option Pattern)
    (reads : ∀ q : Node m, decode (view.wire q) = some (Node.readback m q))
    (start : Pattern) (good : run.Invariant (initial m start)) (r : Report) :
    (∃ w, Relation.ReflTransGen (ReferenceStep.Step targetEnv l) (load layout sort start) w ∧
      terminalAt layout sort decode (ReferenceStep.Step targetEnv l) w r) ↔
    ∃ t, Relation.ReflTransGen (SourceStep env m.language m.spec) start t ∧ sourceReport env m.language m.spec t = some r := by
  rw [← ReferenceStep.LinearCongruence.steps_eq targetEnv check]
  exact reachable_report run decode reads start good r

#print axioms reachable_report_schematic

/-- A state on an infinite path remains active there even when a sibling
branch has a terminal report. -/
theorem infinite_no_terminal (decode : Pattern → Option Pattern) (step : Pattern → Pattern → Prop)
    (layout : Layout) (sort : String) (path : Nat → Pattern) (next : ∀ i, step (path i) (path (i+1))) (i : Nat) (r : Report) :
    ¬ terminalAt layout sort decode step (path i) r := fun h => h.1 ⟨_,next i⟩

end Faults
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
