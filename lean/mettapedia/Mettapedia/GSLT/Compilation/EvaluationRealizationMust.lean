module

public import Mettapedia.GSLT.Compilation.EvaluationStrictProgress
public import Mettapedia.GSLT.Compilation.EvaluationCommitMust
import all Mettapedia.GSLT.Compilation.EvaluationStrictTransitions

/-! # Universal eventual values of a realized evaluation machine

Between two contractions the remaining administrative work strictly decreases.
At a contraction the unique decomposition gives all and only the successors
of the plugged source term. These facts transport a universal value query
for any predicate, including on infinite-state and branching systems.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep machine_source_step)
open Mettapedia.GSLT.InevitableObservation (Inevitable)
open Mettapedia.Machines.Refocusing (BranchingStrategy)
open private fromConfig_readback from Mettapedia.GSLT.Compilation.EvaluationStrictTransitions

namespace Realization
variable {m : Machine} {layout : Layout} {l : LanguageDef.Source} {sort : String} {env targetEnv : RelationEnv}
variable {view : Rendering m layout sort} (run : Realization m layout l sort env targetEnv view)

/-- The only successful local observation is a published root value. -/
def Done (P : Pattern → Prop) : Node m → Prop
  | .done v => P v.1
  | _ => False

private theorem ready_moves {i : (Sig m).Kind} (ctx : Frames m i) (r : (Sig m).Redex i) (u : Pattern) :
    SourceStep env m.language m.spec (ctx.plug r.1) u ↔ ∃ v ∈ (m.strategy env).contract r, ctx.plug v = u := by
  have atRedex := (m.spec.declaration.unique m.admitted.strategy.wellFormed ()).redex ctx r
  change m.spec.declaration.decompose () (ctx.plug r.1) = .redex ctx r at atRedex
  refine (machine_source_step m env (ctx.plug r.1) u).symm.trans ?_
  simp only [BranchingStrategy.source,atRedex]
  exact List.mem_map

private theorem value_terminal (v : (Sig m).Value ()) (u : Pattern) : ¬ SourceStep env m.language m.spec v.1 u := by
  rw [← machine_source_step m env]
  simp only [BranchingStrategy.source,Declaration.decompose,v.2,↓reduceDIte]
  exact List.not_mem_nil

private theorem ready_not_value {i : (Sig m).Kind} (ctx : Frames m i) (r : (Sig m).Redex i) :
    m.spec.declaration.isValue (ctx.plug r.1) ≠ true := by
  intro hv
  have unique := (m.spec.declaration.unique m.admitted.strategy.wellFormed ()).redex ctx r
  change m.spec.declaration.decompose () (ctx.plug r.1) = .redex ctx r at unique
  simp [Declaration.decompose,hv] at unique

private theorem scan_reads {s : Mettapedia.Machines.Refocusing.State (Sig m) ()} {q : Node m}
    (step : Local m env (.scanning s) q) : Node.readback m (.scanning s) = Node.readback m q := by
  cases step with
  | search tick read => exact ((m.strategy env).searchStep_readback tick).symm.trans (fromConfig_readback read).symm
  | halt => rfl

/-- Every intervening scan has one enabled move and strictly less credit.
This is the finite progress measure also used for recurring contractions. -/
private theorem through_scans (t : Pattern) (P : Pattern → Prop)
    (atReady : ∀ {i} (ctx : Frames m i) (r : (Sig m).Redex i), run.Invariant (.ready ctx r) → ctx.plug r.1 = t →
      Inevitable (Local m env) (Done P) (.ready ctx r))
    (atDone : ∀ v : (Sig m).Value (), v.1 = t → Inevitable (Local m env) (Done P) (.done v))
    (p : Node m) (inv : run.Invariant p) (reads : Node.readback m p = t) : Inevitable (Local m env) (Done P) p := by
  suffices all : ∀ rank (q : Node m), Node.credit m q < rank → run.Invariant q → Node.readback m q = t →
      Inevitable (Local m env) (Done P) q from all _ p (Nat.lt_succ_self _) inv reads
  intro rank
  induction rank with
  | zero => intro q lt; omega
  | succ rank ih =>
    intro q less good seen
    cases q with
    | ready ctx r => exact atReady ctx r good seen
    | done v => exact atDone v seen
    | scanning s =>
      obtain ⟨z,next⟩ := run.scans s good
      apply Inevitable.progress ⟨z,next⟩
      intro q moved
      have decreases := admin_credit moved rfl
      exact ih q (by omega) (run.preserves good moved) ((scan_reads moved).symm.trans seen)

private theorem local_of_source (P : Pattern → Prop) {t : Pattern}
    (must : Inevitable (SourceStep env m.language m.spec) (fun u => m.spec.declaration.isValue u = true ∧ P u) t) :
    ∀ p, run.Invariant p → Node.readback m p = t → Inevitable (Local m env) (Done P) p := by
  induction must with
  | @hit t hit =>
    intro p good read
    refine run.through_scans t P ?_ ?_ p good read
    · intro i ctx red _ eq
      clear read
      subst t
      exact (ready_not_value ctx red hit.1).elim
    · intro v eq
      clear read
      subst t
      exact .hit hit.2
  | @progress t live _ ih =>
    intro p good read
    refine run.through_scans t P ?_ ?_ p good read
    · intro i ctx red inv eq
      clear read
      subst t
      obtain ⟨u,move⟩ := live
      obtain ⟨v,takes,_⟩ := (ready_moves ctx red u).mp move
      apply Inevitable.progress ⟨_,.contract takes⟩
      intro q e
      cases e with
      | @contract _ _ _ a candidate =>
        exact ih (ctx.plug a) ((ready_moves ctx red _).mpr ⟨a,candidate,rfl⟩) _ (run.preserves inv (.contract candidate)) rfl
    · intro v eq
      clear read
      subst t
      obtain ⟨u,move⟩ := live
      exact (value_terminal v u move).elim

private theorem source_of_local (P : Pattern → Prop) {p : Node m} (must : Inevitable (Local m env) (Done P) p) :
    Inevitable (SourceStep env m.language m.spec) (fun u => m.spec.declaration.isValue u = true ∧ P u) (Node.readback m p) := by
  induction must with
  | @hit p hit =>
    cases p with
    | done v => exact .hit ⟨v.2,hit⟩
    | scanning | ready => contradiction
  | @progress p live _ ih =>
    cases p with
    | scanning s =>
      obtain ⟨q,next⟩ := live
      exact (scan_reads next).symm ▸ ih q next
    | ready ctx r =>
      obtain ⟨q,transition⟩ := live
      have enabled : ∃ t, SourceStep env m.language m.spec (ctx.plug r.1) t := by
        cases transition with
        | @contract _ _ _ v takes => exact ⟨_,(ready_moves ctx r _).mpr ⟨v,takes,rfl⟩⟩
      apply Inevitable.progress enabled
      intro u step
      obtain ⟨v,takes,rfl⟩ := (ready_moves ctx r u).mp step
      exact ih _ (.contract takes)
    | done => obtain ⟨_,impossible⟩ := live; cases impossible

/-- Exact for all maximal paths. A divergent path or a stuck nonvalue can
refute the goal. The observation examines only the root publication. -/
theorem must_value (P : Pattern → Prop) (start : Pattern) (inv : run.Invariant (initial m start)) :
    Inevitable (SourceStep env m.language m.spec) (fun v => m.spec.declaration.isValue v = true ∧ P v) start ↔
    Inevitable (Step targetEnv l) (fun w => ∃ v, w = value layout sort v ∧ P v) (load layout sort start) := by
  let rel := fun p w => run.Invariant p ∧ w = view.wire p
  have forth : ∀ p w, rel p w → ∀ q, Local m env p q → ∃ z, Step targetEnv l w z ∧ rel q z := by
    rintro p _ ⟨ok,rfl⟩ q e
    exact ⟨_,(run.steps _ ok _).mpr ⟨q,e,rfl⟩,run.preserves ok e,rfl⟩
  have back : ∀ p w, rel p w → ∀ z, Step targetEnv l w z → ∃ q, Local m env p q ∧ rel q z := by
    rintro p _ ⟨ok,rfl⟩ z e
    obtain ⟨q,step,wire⟩ := (run.steps _ ok _).mp e
    exact ⟨q,step,run.preserves ok step,wire⟩
  have initialRel : rel (initial m start) (load layout sort start) := ⟨inv,(view.loaded start).symm⟩
  constructor
  · intro yes
    have onNodes := run.local_of_source P yes _ inv rfl
    refine Control.AuthoredEvaluation.Must.carry (rel := rel) ?_ forth back onNodes _ initialRel
    rintro p _ ⟨_,rfl⟩ hit
    cases p with
    | done v => exact ⟨v.1,view.finished v,hit⟩
    | scanning | ready => contradiction
  · intro yes
    apply source_of_local P (p := initial m start)
    refine Control.AuthoredEvaluation.Must.carry (rel := fun w p => rel p w) ?_
      (fun _ _ h => back _ _ h) (fun _ _ h => forth _ _ h) yes _ initialRel
    rintro _ p ⟨_,rfl⟩ ⟨v,wire,hit⟩
    obtain ⟨val,rfl,rfl⟩ := view.terminal p v wire.symm
    exact hit

/-- A loaded value still has to publish. Every execution does so. -/
theorem loaded_value (P : Pattern → Prop) (v : (Sig m).Value ()) (accept : P v.1)
    (inv : run.Invariant (initial m v.1)) :
    Inevitable (Step targetEnv l) (fun w => ∃ u, w = value layout sort u ∧ P u) (load layout sort v.1) :=
  (run.must_value P v.1 inv).mp (.hit ⟨v.2,accept⟩)

/-- Even if another branch publishes a value, a single infinite source path
precludes guaranteed publication of any desired value. -/
theorem divergent_refutes (P : Pattern → Prop) {start : Pattern} (inv : run.Invariant (initial m start))
    (path : Nat → Pattern) (first : path 0 = start) (next : ∀ i, SourceStep env m.language m.spec (path i) (path (i+1))) :
    ¬ Inevitable (Step targetEnv l) (fun w => ∃ u, w = value layout sort u ∧ P u) (load layout sort start) := by
  intro must
  have source := (run.must_value P start inv).mpr must
  apply ((InevitableObservation.maximal_runs_iff start).mp source).1
  refine ⟨path,first,fun i => ⟨?_,next i⟩⟩
  rintro ⟨val,_⟩
  exact value_terminal (env := env) (m := m) ⟨path i,val⟩ _ (next i)

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open NamesOnTheStep (Expr)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open LanguageDef.SortedRewriting (collectionFreeContexts)
open Uniform.DemandTransformation (current)
open Uniform.EquationRules (placeRow moves)

/-- The target uses the actual public backend's finite maximal or infinite
productive commit executions. Only a published Done row can satisfy the goal. -/
theorem must_committed (out : DerivedEvaluator.Output) {root : String} {guestEnv hostEnv : RelationEnv}
    {rendering : Rendering m out.code.layout root}
    (sys : Realization m out.code.layout out.entry.language.eraseBinderMetadata root guestEnv hostEnv rendering)
    (P : Pattern → Prop) (start : Pattern) (good : sys.Invariant (initial m start))
    (provider : out.Provider hostEnv) (free : out.entry.language.eraseBinderMetadata.isEquationFree = true)
    (bound : List TypeExpr) (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (typed : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound (.base out.code.sort)
      (load out.code.layout root start)) {O : Type} [DecidableEq O] [Infinite O] (physical : SState O)
    (reads : ReadsBag physical {current (placeRow bound (.base out.code.sort) (load out.code.layout root start))}) :
    (∀ word, MaximalCommitExecutions.Physical (Uniform.DemandRules.premiseRelations hostEnv out.entry.language.eraseBinderMetadata)
      out.target.clauses moves physical (placeRow bound (.base out.code.sort) (load out.code.layout root start)) word →
      EvaluationCommitMust.Hits (fun row => ∃ v, row = placeRow bound (.base out.code.sort) (value out.code.layout root v) ∧ P v) word) ↔
    Inevitable (SourceStep guestEnv m.language m.spec) (fun v => m.spec.declaration.isValue v = true ∧ P v) start := by
  let hit := fun u => ∃ v, u = value out.code.layout root v ∧ P v
  have actual := (EvaluationCommitMust.equationFree out hostEnv provider free bound legal hit _ typed physical reads).trans
    (sys.must_value P start good).symm
  have pred : (fun row : Expr => ∃ u, row = placeRow bound (.base out.code.sort) u ∧ hit u) =
      (fun row => ∃ v, row = placeRow bound (.base out.code.sort) (value out.code.layout root v) ∧ P v) := by
    funext row
    apply propext
    constructor
    · rintro ⟨_,wire,v,rfl,yes⟩
      exact ⟨v,wire,yes⟩
    · rintro ⟨v,wire,yes⟩
      exact ⟨_,wire,v,rfl,yes⟩
  exact pred ▸ actual

end Realization
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
