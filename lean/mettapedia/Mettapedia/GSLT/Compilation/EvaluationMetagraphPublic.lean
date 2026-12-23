module

public import Mettapedia.OSLF.MeTTaIL.LinearCongruence

public import Mettapedia.GSLT.Compilation.EvaluationMetagraphScheduling

/-! # Public evaluator queries against a root in a live metagraph

The source of both targets is the same authored module and evaluation
declaration. The metagraph executes directly on the selected occurrence;
the public Transform program executes the generated frames. Finite value
queries agree even with intervening evaluations at other roots. The
must comparison uses the scheduler of the queried root. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph (World)
open LanguageDef.ModuleSource (Module ApplicationPolicy)
open Control.AuthoredEvaluation (Machine SourceStep)
open EvaluationMetagraphValues (tree)
open EvaluationMachineLowering (load value)
open InevitableObservation (Inevitable)
namespace PositionedEvaluation
variable {O : Type} [DecidableEq O]

def Published (m : Machine) (env : RelationEnv) (w : World O) (o : O) (goal : Pattern) : Prop :=
  (∃ out, Relation.ReflTransGen (worldStep m env) w out ∧ out.sees o = some (tree goal)) ∧
  m.spec.declaration.isValue goal = true

theorem published_iff (m : Machine) (env : RelationEnv) (w : World O) (o : O) (s goal : Pattern)
    (read : w.sees o = some (tree s)) :
    Published m env w o goal ↔ Relation.ReflTransGen (SourceStep env m.language m.spec) s goal ∧
      m.spec.declaration.isValue goal = true :=
  and_congr_left' (world_reach m env read)

def PublicValue {O : Type} [DecidableEq O] (m : Machine) (out : DerivedEvaluator.Output) (sort : String)
    (w : World O) (o : O) (s goal : Pattern) : Prop :=
  ((∃ depth fuel, out.target.reach RelationEnv.empty [] (load out.code.layout sort s) (value out.code.layout sort goal)
    fuel depth = .yes) ↔ Published m RelationEnv.empty w o goal) ∧
  (∀ fuel depth, out.target.reach RelationEnv.empty [] (load out.code.layout sort s) (value out.code.layout sort goal)
    fuel depth = .no → ¬Published m RelationEnv.empty w o goal)

end PositionedEvaluation

open PositionedEvaluation (Published PublicValue atRoot rootStep published_iff root_must)
namespace EvaluationMachineLowering
variable {lib : ModuleProgram.Library} {src : Module} {text sort : String} {supply : List String} {pol : ApplicationPolicy}
variable {O : Type} [DecidableEq O] (w : World O) (o : O) (s v : Pattern) (viewAt : w.sees o = some (tree s))
include viewAt

theorem SortedExecution.Prepared.metagraph_value (p : SortedExecution.Prepared lib src text sort supply pol)
    (ok : p.accepts s v = true) : PublicValue p.machine p.out sort w o s v := by
  simpa only [PublicValue,published_iff p.machine RelationEnv.empty w o s v viewAt] using p.closed_value_iff s v ok

theorem BindingExecution.Prepared.metagraph_value (p : BindingExecution.Prepared lib src text sort supply pol)
    (ok : p.accepts s v = true) : PublicValue p.machine p.out sort w o s v := by
  simpa only [PublicValue,published_iff p.machine RelationEnv.empty w o s v viewAt] using p.closed_value_iff s v ok

/-- The generated query uses the fixed-input matcher. -/
theorem SortedExecution.Prepared.metagraph_must_fixed (p : SortedExecution.Prepared lib src text sort supply pol)
    (env targetEnv : RelationEnv) (rows : p.guest.SortedRows env) (P : Pattern → Prop)
    (well : BindingExecution.Object p.machine.language sort s) :
    Inevitable (rootStep p.machine env o) (atRoot o (fun v => p.machine.spec.declaration.isValue v = true ∧ P v)) w ↔
      Inevitable (Fixed.Step targetEnv p.out.entry.language.eraseBinderMetadata) (fun u => ∃ v, u = value p.out.code.layout sort v ∧ P v)
        (load p.out.code.layout sort s) :=
  (root_must p.machine env viewAt _).trans (p.must_value env targetEnv rows P s well)

theorem BindingExecution.Prepared.metagraph_must_fixed (p : BindingExecution.Prepared lib src text sort supply pol)
    (env targetEnv : RelationEnv) (rows : p.guest.entry.SortedRows env) (P : Pattern → Prop)
    (well : BindingExecution.Object p.machine.language sort s) :
    Inevitable (rootStep p.machine env o) (atRoot o (fun v => p.machine.spec.declaration.isValue v = true ∧ P v)) w ↔
      Inevitable (Fixed.Step targetEnv p.out.entry.language.eraseBinderMetadata) (fun u => ∃ v, u = value p.out.code.layout sort v ∧ P v)
        (load p.out.code.layout sort s) :=
  (root_must p.machine env viewAt _).trans (p.must_value env targetEnv rows P s well)

/-- A declaration check transports the universal observation over
the entire successor relation, including arbitrary named inputs. -/
theorem SortedExecution.Prepared.metagraph_must (p : SortedExecution.Prepared lib src text sort supply pol)
    (env targetEnv : RelationEnv) (rows : p.guest.SortedRows env) (P : Pattern → Prop)
    (reading : LinearCongruence.enabled p.out.entry.language.eraseBinderMetadata)
    (well : BindingExecution.Object p.machine.language sort s) :
    Inevitable (rootStep p.machine env o) (atRoot o (fun v => p.machine.spec.declaration.isValue v = true ∧ P v)) w ↔
      Inevitable (Step targetEnv p.out.entry.language.eraseBinderMetadata) (fun u => ∃ v, u = value p.out.code.layout sort v ∧ P v)
        (load p.out.code.layout sort s) := by
  rw [← LinearCongruence.steps_eq targetEnv reading]
  exact p.metagraph_must_fixed w o s viewAt env targetEnv rows P well

theorem BindingExecution.Prepared.metagraph_must (p : BindingExecution.Prepared lib src text sort supply pol)
    (env targetEnv : RelationEnv) (rows : p.guest.entry.SortedRows env) (P : Pattern → Prop)
    (reading : LinearCongruence.enabled p.out.entry.language.eraseBinderMetadata)
    (well : BindingExecution.Object p.machine.language sort s) :
    Inevitable (rootStep p.machine env o) (atRoot o (fun v => p.machine.spec.declaration.isValue v = true ∧ P v)) w ↔
      Inevitable (Step targetEnv p.out.entry.language.eraseBinderMetadata) (fun u => ∃ v, u = value p.out.code.layout sort v ∧ P v)
        (load p.out.code.layout sort s) := by
  rw [← LinearCongruence.steps_eq targetEnv reading]
  exact p.metagraph_must_fixed w o s viewAt env targetEnv rows P well

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open LanguageDef.SortedRewriting (collectionFreeContexts)
open Uniform.DemandTransformation (current)
open Uniform.EquationRules (placeRow moves)

/-- The demand program exposes maximal visible commits. On the shared graph
all roots can run. Before the selected root reaches its goal, the extra
hypothesis excludes infinite sequences involving only other roots. -/
theorem StrictExecution.Realization.interleaved_commits {m : Machine} (out : DerivedEvaluator.Output) {root : String}
    {env host : RelationEnv} {rendering : StrictExecution.Rendering m out.code.layout root}
    (sys : StrictExecution.Realization m out.code.layout out.entry.language.eraseBinderMetadata root env host rendering)
    (P : Pattern → Prop) (good : sys.Invariant (StrictExecution.initial m s))
    (provider : out.Provider host) (free : out.entry.language.eraseBinderMetadata.isEquationFree = true)
    (bound : List Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (typed : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound (.base out.code.sort)
      (load out.code.layout root s)) {I : Type} [DecidableEq I] [Infinite I] (seed : SState I)
    (reads : ReadsBag seed {current (placeRow bound (.base out.code.sort) (load out.code.layout root s))}) :
    let visible := fun v => m.spec.declaration.isValue v = true ∧ P v
    Inevitable (PositionedEvaluation.worldStep m env) (atRoot o visible) w ↔
      (∀ word, MaximalCommitExecutions.Physical (Uniform.DemandRules.premiseRelations host out.entry.language.eraseBinderMetadata)
          out.target.clauses moves seed (placeRow bound (.base out.code.sort) (load out.code.layout root s)) word →
        EvaluationCommitMust.Hits (fun row => ∃ v, row = placeRow bound (.base out.code.sort) (value out.code.layout root v) ∧ P v) word) ∧
      PositionedEvaluation.NoForeignDivergence m env o visible w := by
  dsimp only []
  rw [PositionedEvaluation.world_must_iff m env viewAt]
  exact and_congr_left' (sys.must_committed out P s good provider free bound legal typed seed reads).symm

end EvaluationMachineLowering
end Mettapedia.GSLT.Compilation
