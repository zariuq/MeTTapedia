module

public import Mettapedia.GSLT.Compilation.DispatchBranchingRefinement
public import Mettapedia.GSLT.Compilation.EvaluationCommitMust

/-! # Universal dispatch observations over actual Transform commits -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchBranchingRefinement
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.LinearCongruence (enabled steps_eq)
open AuthoredDispatchMachine (Derived)
open DerivedEvaluator (Output)
open DispatchRunRefinement (Budget guest checkpoint)
open DispatchSourceResolution (Result MustResolve)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Uniform.DemandTransformation (current)
open Uniform.EquationRules (placeRow moves)

variable {O : Type} [DecidableEq O] [Infinite O]

/-- Every maximal visible commitment history of the chosen backend meets
the publication predicate iff every maximal source service execution does.
The initial occurrence is the encoded invocation at its control-state sort.
Infinite histories are single firing runs with infinitely many commits. -/
theorem maximal_commits_iff (out : Output) (env : RelationEnv) (budget : Budget) (w : Pattern) (d : Derived)
    (port : out.boundary = .dispatch d) {as : List Result} (ok : check out env budget w = some as)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (provider : out.Provider env)
    (reading : enabled out.entry.language.eraseBinderMetadata)
    (accept : Result → Prop) (typed : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty
      [] (.base out.code.sort) (checkpoint out d (.scan 0 w))) (initial : SState O)
    (reads : ReadsBag initial {current (placeRow [] (.base out.code.sort) (checkpoint out d (.scan 0 w)))}) :
    (∀ word, MaximalCommitExecutions.Physical (Uniform.DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata)
      out.target.clauses moves initial (placeRow [] (.base out.code.sort) (checkpoint out d (.scan 0 w))) word →
      EvaluationCommitMust.Hits (fun row => ∃ x, row = placeRow [] (.base out.code.sort) x ∧
        publication ⟨out,d,env,budget⟩ accept x) word) ↔
      MustResolve (guest d env) d.declaration.arms w accept := by
  have law := checked_must out env budget w d port ok accept
  rw [← steps_eq env reading] at law
  exact (EvaluationCommitMust.equationFree out env provider free []
    (fun _ => LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty) _ _ typed initial reads).trans
    (law.2.trans law.1.symm)

end Mettapedia.GSLT.Compilation.DispatchBranchingRefinement
