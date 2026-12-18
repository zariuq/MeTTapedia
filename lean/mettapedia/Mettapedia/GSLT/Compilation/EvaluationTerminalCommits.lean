module

public import Mettapedia.GSLT.Compilation.EvaluationFaultReadback

/-! # Terminal evaluator reports on a physical Transform store

A complete observation may contain zero further commits while internal demand
firings are still available. A represented typed state has such an observation
exactly when no transition of the emitted evaluator is possible.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DerivedEvaluator
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open NamesOnTheStep (Expr)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts sortedStep_preserves)
open Mettapedia.GSLT.Compilation.Uniform
open DemandTransformation
open EquationRules (placeRow moves)

/-- At either public backend, every enabled commit from a typed input is a
reference successor and every such successor supplies an enabled commit. -/
theorem enabled_iff (out : Output) (env : RelationEnv) (provider : out.Provider env)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (bound : List TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty) {s : Pattern}
    (typed : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound (.base out.code.sort) s) :
    (∃ row, out.emittedMoves env (placeRow bound (.base out.code.sort) s) row) ↔
    ∃ t, Step env out.entry.language.eraseBinderMetadata s t := by
  have actual := compiled_target out
  cases b : out.installed.backend with
  | uniform =>
    have standard : ModuleProgram.compileAt [] out.code.module_ (.base out.code.sort) out.names = .ok out.target := by
      simpa only [ModuleProgram.compileAt,out.read,b,Certifies] using actual
    have same := Except.ok.inj (((ModuleProgram.compileAt_iff ..).mp standard).1.symm.trans out.read)
    have rows : out.target.entry.SortedRows env := same ▸ (provider b).1
    have data : QueryPremises.DataRows env out.target.entry.language := same ▸ (provider b).2
    have clean : out.target.entry.language.eraseBinderMetadata.isEquationFree = true := same ▸ free
    unfold Output.emittedMoves
    rw [←same] at typed ⊢
    let input : ObjectTerm out.target.entry.language.eraseBinderMetadata bound (.base out.code.sort) := ⟨s,typed⟩
    have reads := ModuleProgram.equationFree_move_rows standard clean env rows data bound (legal b) input
    constructor
    · rintro ⟨w,move⟩
      obtain ⟨t,_,step⟩ := (reads w).mp move
      exact ⟨_,step⟩
    · rintro ⟨t,step⟩
      have well := sortedStep_preserves ((ModuleProgram.referenceStep_iff_sorted standard env rows bound (legal b) typed).mp step)
      exact ⟨_,(reads _).mpr ⟨⟨t,well⟩,rfl,step⟩⟩
  | forwardDeclarations =>
    have forward : DeclaredRewriteRules.compileAt? out.entry (.base out.code.sort) = some out.target := by
      simpa only [b,Certifies] using actual
    have program := (DeclaredRewriteRules.compileAt_spec forward).2
    have data := TypedCorrespondence.isData_of_wellSorted typed
    constructor
    · rintro ⟨w,move⟩
      obtain ⟨t,_,step⟩ := DeclaredRewriteRules.move_decodes program bound (.base out.code.sort) move
      exact ⟨_,step⟩
    · rintro ⟨t,step⟩
      exact ⟨_,EquationRules.moveRelation,List.mem_cons_self,(DeclaredRewriteRules.move_iff program bound _ data).mpr step⟩

theorem zero_commits_iff (out : Output) (env : RelationEnv) (provider : out.Provider env)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (bound : List TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty) {s : Pattern}
    (typed : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound (.base out.code.sort) s)
    {O : Type} [DecidableEq O] [Infinite O] (physical : SState O) {bag : Multiset Expr} (reads : ReadsBag physical bag)
    (currentRow : AtRow (DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata) out.target.clauses
      (placeRow bound (.base out.code.sort) s) bag) :
    let x := placeRow bound (.base out.code.sort) s
    MaximalCommitExecutions.Physical (DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata)
      out.target.clauses moves physical x (.finite 0 (fun _ => x)) ↔ ¬∃ t, Step env out.entry.language.eraseBinderMetadata s t :=
  (MaximalCommitExecutions.terminal_iff (moves := moves) out.moded reads currentRow).trans
    (not_congr (enabled_iff out env provider free bound legal typed))

open EvaluationMachineLowering StrictExecution
open Control.AuthoredEvaluation (Machine Report)

/-- Complete refusal of a next commit and the decoded payload certify exactly the
terminal report of the source-machine node. The current bag may retain arbitrary sound derived rows. -/
theorem physical_report {m : Machine} (out : Output) (root : String) {guestEnv hostEnv : RelationEnv}
    {view : Rendering m out.code.layout root} (sys : StrictExecution.Realization m out.code.layout out.entry.language.eraseBinderMetadata root guestEnv hostEnv view)
    (decode : Pattern → Option Pattern) (decodes : ∀ q : Node m, decode (view.wire q) = some (Node.readback m q))
    (q : Node m) (ok : sys.Invariant q) (r : Report) (provider : out.Provider hostEnv)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (bound : List TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (typed : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound (.base out.code.sort) (view.wire q))
    {O : Type} [DecidableEq O] [Infinite O] (physical : SState O) {bag : Multiset Expr} (reads : ReadsBag physical bag)
    (currentRow : AtRow (DemandRules.premiseRelations hostEnv out.entry.language.eraseBinderMetadata) out.target.clauses
      (placeRow bound (.base out.code.sort) (view.wire q)) bag) :
    let x := placeRow bound (.base out.code.sort) (view.wire q)
    (MaximalCommitExecutions.Physical (DemandRules.premiseRelations hostEnv out.entry.language.eraseBinderMetadata)
       out.target.clauses moves physical x (.finite 0 (fun _ => x)) ∧ Faults.payload out.code.layout root decode (view.wire q) r) ↔
    Faults.report m guestEnv q = some r :=
  (and_congr_left' (zero_commits_iff out hostEnv provider free bound legal typed physical reads currentRow)).trans
    (Faults.terminal_reading sys decode decodes q ok r)

end Mettapedia.GSLT.Compilation.DerivedEvaluator
