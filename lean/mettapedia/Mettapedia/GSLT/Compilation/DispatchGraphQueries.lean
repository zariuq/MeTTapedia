module

public import Mettapedia.GSLT.Compilation.DispatchGraphObservations
public import Mettapedia.GSLT.Compilation.DispatchPositiveSearch
public import Mettapedia.GSLT.Compilation.DispatchMaximalCommits

/-! # Public reach and maximal commitment observations for cyclic dispatch -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchGraphObservations
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.LinearCongruence (enabled steps_eq)
open AuthoredDispatchMachine (Derived)
open DerivedEvaluator (Output)
open DispatchRunRefinement (Budget guest visible publish checkpoint visible_publish publish_injective)
open DispatchSourceResolution (Result Resolves MustResolve)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Uniform.DemandTransformation (current)
open Uniform.EquationRules (placeRow moves)

theorem positive_reach (out : Output) (env : RelationEnv) (b : Budget) (w : Pattern) (d : Derived) (c : Comparison)
    (port : out.boundary = .dispatch d) (ok : compareGraphs out env b w = some c) (same : agrees out d c = true)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (provider : out.Provider env)
    (reading : enabled out.entry.language.eraseBinderMetadata)
    (r : Result) (typedStart : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty
      [] (.base out.code.sort) (checkpoint out d (.scan 0 w))) (typedGoal : OpenPatternWellSorted
      out.entry.language.eraseBinderMetadata FreeTypeContext.empty [] (.base out.code.sort) (publish out d r)) :
    (∃ depth fuel, out.target.reach env [] (checkpoint out d (.scan 0 w)) (publish out d r) fuel depth = .yes) ↔
      ∃ n, ∀ k ≥ n, r ∈ DispatchPositiveSearch.answers (guest d env) d.declaration.arms w k :=
  (public_exact _ _ _ _ _ _ port ok same free provider reading r typedStart typedGoal).1.trans
    ((DispatchPositiveSearch.exact_answers _ _ _).eventually r)

variable {O : Type} [DecidableEq O] [Infinite O]

theorem maximal_commits_iff (out : Output) (env : RelationEnv) (b : Budget) (w : Pattern) (d : Derived) (c : Comparison)
    (port : out.boundary = .dispatch d) (ok : compareGraphs out env b w = some c) (same : agrees out d c = true)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (provider : out.Provider env)
    (reading : enabled out.entry.language.eraseBinderMetadata)
    (accept : Result → Prop) (typed : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty
      [] (.base out.code.sort) (checkpoint out d (.scan 0 w))) (initial : SState O)
    (reads : ReadsBag initial {current (placeRow [] (.base out.code.sort) (checkpoint out d (.scan 0 w)))}) :
    (∀ word, MaximalCommitExecutions.Physical (Uniform.DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata)
      out.target.clauses moves initial (placeRow [] (.base out.code.sort) (checkpoint out d (.scan 0 w))) word →
      EvaluationCommitMust.Hits (fun row => ∃ x, row = placeRow [] (.base out.code.sort) x ∧
        ∃ r, x = publish out d r ∧ accept r) word) ↔ MustResolve (guest d env) d.declaration.arms w accept := by
  let goal := fun x => ∃ r, x = publish out d r ∧ accept r
  have normalized : (fun r => goal (publish out d r)) = accept := by
    funext r
    apply propext
    constructor
    · rintro ⟨r',eq,good⟩
      exact (publish_injective out d eq) ▸ good
    · intro good; exact ⟨r,rfl,good⟩
  have visibleGoal : (fun x => visible out d x = true ∧ goal x) = goal := by
    funext x
    apply propext
    exact ⟨And.right,fun h => ⟨by obtain ⟨r,rfl,_⟩ := h; exact visible_publish _ _ _,h⟩⟩
  have law := ((agreement_iff _ _ _ _ _ (compare_correct _ _ _ _ _ _ port ok)).mp same).2 goal
  rw [normalized,visibleGoal,← steps_eq env reading] at law
  exact (EvaluationCommitMust.equationFree out env provider free []
    (fun _ => LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty) goal _ typed initial reads).trans law.symm

end Mettapedia.GSLT.Compilation.DispatchGraphObservations
