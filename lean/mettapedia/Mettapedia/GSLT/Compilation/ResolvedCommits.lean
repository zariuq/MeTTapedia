module

public import Mettapedia.GSLT.Compilation.ControlledCommitTraces
public import Mettapedia.GSLT.Compilation.ModuleProgram
public import Mettapedia.GSLT.Control.OccurrenceProfileFibration

/-! # Controllers on the public compiler's committed object rows -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ResolvedCommits

open ComputationQuotient (Split)
open ControlledCommitTraces (gated physical_word)
variable {M : Type*}

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Mettapedia.GSLT.Compilation.Uniform
open DemandTransformation (AtRow current)
open CompiledMoveObservations.Language (objectSystem row)
open IndexedOperational (ExecutionPath)

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open RuleSyntax.ComputedConditions (Relations)
open Uniform.DemandTransformation (Clause)

abbrev PhysicalWord {O : Type} [DecidableEq O] (R : Relations) (clauses : List Clause)
    (physical : SState O) (advance : Expr → M → M → Prop) (m n : M) (word : List Expr) (out : Expr) :=
  ∃ (finish : SState O) (bag : Multiset Expr) (tags : List (Option Expr)),
    Split.Trace (gated (DemandCommitTraces.Occurrences.Occurs R clauses EquationRules.moves) advance)
      (physical,m) tags (finish,n) ∧ tags.filterMap id = word ∧ ReadsBag finish bag ∧ AtRow R clauses out bag

abbrev SourceWord (env : RelationEnv) (lang : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr)
    (start : ObjectTerm lang bound type) (word : List Expr) (out : Expr) :=
  ∃ t, ∃ p : ExecutionPath (objectSystem env lang bound type) start t,
    StoppingMonitor.letters (CompiledMoveObservations.reading
      (TypedEquations.ObjectMove env lang bound type) (row lang bound type)) p = word ∧ row lang bound type t = out

variable {library : ModuleProgram.Library} {source : Mettapedia.GSLT.LanguageDef.ModuleSource.Module}
  {policy : Mettapedia.GSLT.LanguageDef.ModuleSource.ApplicationPolicy} {type : TypeExpr} {supply : List String}
  {output : ModuleProgram.Output type}
  (emitted : ModuleProgram.compileAt library source type supply policy = .ok output)
  (env : RelationEnv) (sorted : output.entry.SortedRows env)
  (data : QueryPremises.DataRows env output.entry.language)
  (bound : List TypeExpr) (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
  (start : ObjectTerm output.entry.language.eraseBinderMetadata bound type)
  {O : Type} [DecidableEq O] [Infinite O] (physical : SState O)
  (loaded : ReadsBag physical {current (row _ _ _ start)})

include emitted sorted data legal loaded in
/-- The controller gates actual firings at the compiler's committed row interface. -/
theorem emitted_control (advance : Expr → M → M → Prop) (m n : M) (word : List Expr) (out : Expr) :
    let lang := output.entry.language.eraseBinderMetadata
    PhysicalWord (DemandRules.premiseRelations env lang) output.clauses physical advance m n word out ↔
      SourceWord env lang bound type start word out ∧ Split.Trace advance m word n := by
  dsimp only [PhysicalWord]
  have verified := (ModuleProgram.correct emitted env sorted data).1
  obtain ⟨program, compiled, _, words⟩ := CompiledMoveObservations.Language.compiled_words verified
  have stored := ((ModuleProgram.compileAt_iff (policy := policy) ..).mp emitted).2.2
  obtain rfl : program = output.clauses := Except.ok.inj (compiled.symm.trans stored)
  have moded := (EquationRules.clausesOf_spec compiled).2.2.2
  rw [physical_word moded loaded (CommittedStopping.initialized _ _ _)]
  exact and_congr (words bound legal start word out) Iff.rfl

include emitted sorted data legal loaded in
/-- A policy may publish any typed answer at a permitted prefix. For a
row-observing policy, publication on the installed controlled Transform
program agrees with publication along a sorted source execution. -/
theorem emitted_reports {Answer : Type*} (p : HistoryResolver.Policy (Quiver.SingleObj.star Expr) Answer)
    (word : List Expr) (out : Expr) (answer : Answer) :
    let lang := output.entry.language.eraseBinderMetadata
    let history := Quiver.SingleObj.listToPath word.reverse
    (PhysicalWord (DemandRules.premiseRelations env lang) output.clauses physical
        (ControlledCommitTraces.follow p) [] word.reverse word out ∧ p.publish history answer) ↔
      SourceWord env lang bound type start word out ∧ p.Reports history answer := by
  dsimp only
  have moves := emitted_control emitted env sorted data bound legal start physical loaded
    (ControlledCommitTraces.follow p) [] word.reverse word out
  dsimp only at moves
  rw [moves]
  have recorded := ControlledCommitTraces.follow_trace p word [] word.reverse
  have allowed : Split.Trace (ControlledCommitTraces.follow p) [] word word.reverse ↔
      p.Live (Quiver.SingleObj.listToPath word.reverse) :=
    ⟨fun trace => (recorded.mp ⟨trivial, trace⟩).2,
     fun live => (recorded.mpr ⟨(List.append_nil _).symm, live⟩).2⟩
  rw [allowed]
  exact and_assoc

include emitted sorted data legal loaded in
/-- Composite adequacy for a finite profile of independent committed-row
tests. Each component reads the same whole word. Administrative firings
are invisible to all of them. -/
theorem emitted_profile {Answer : Type*} (base : HistoryResolver.Policy (Quiver.SingleObj.star Expr) Answer)
    (tests : List (HistoryResolver.Policy (Quiver.SingleObj.star Expr) Answer))
    (word : List Expr) (out : Expr) (answer : Answer) :
    let lang := output.entry.language.eraseBinderMetadata
    let history := Quiver.SingleObj.listToPath word.reverse
    let p := Control.OccurrenceProfiles.impose base tests
    (PhysicalWord (DemandRules.premiseRelations env lang) output.clauses physical
        (ControlledCommitTraces.follow p) [] word.reverse word out ∧ p.publish history answer) ↔
      SourceWord env lang bound type start word out ∧ base.Reports history answer ∧
        ∀ test ∈ tests, test.Reports history answer := by
  dsimp only
  exact (emitted_reports emitted env sorted data bound legal start physical loaded _ word out answer).trans
    (and_congr_right fun _ => Control.OccurrenceProfiles.reports_impose base tests _ answer)

end Mettapedia.GSLT.Compilation.ResolvedCommits
