module

public import Mettapedia.GSLT.Compilation.Hosting.Limits.Decision
public import Mettapedia.GSLT.Core.LanguageClasses
public import Mettapedia.GSLT.Compilation.Hosting.DemandRoute

/-!
# No hosting with computable data of a language whose steps are undecidable

`Limits.decidableSteps_of_weak` read backwards. Call the data of a weak correspondence computable
(`ComputableData`) when a function computable on codes gives every source term a related state, `related` and
`shows` are decidable on codes, and `potential` is computable on codes. A source whose one-step relation is not
decidable on codes has no weak correspondence with computable data into any target with computable successor lists
(`not_computableData`); for a strict correspondence it is enough that a computable function gives related states:
then `shows` is not decidable (`strict_shows_not_decidable`).

* **The language of `LanguageClasses.undecidable_steps`** (`undecidableLanguage`) has no such hosting on any such
  target (`undecidableLanguage_unhosted`, strict case `undecidableLanguage_strict_unhosted`).
* **On the step of a program without step premises.** A language whose premises never ask the step, in particular a
  finite program of ground first-order rewrites, has computable successor lists under a relation environment
  computable on codes (`LanguageClasses.successors_of_noStepPremises`), so it is finitely branching, and the language
  of `undecidable_steps` has no hosting with computable data on its reference step (`noStepPremises_unhosted`). One
  such program is the single ground rewrite `A ~> B` (`groundProgram`, `groundProgram_successors`,
  `ground_unhosted`).
* **The may grade is needed** (`may_grade_necessary`). Every presentation that `ModuleProgram.compileAt` accepts is
  hosted in the may sense by the run of its clauses (`DemandRoute.compileAt_may`). When the moves of its object terms
  are not decidable on codes, no weak correspondence with computable data carries them into any target with
  computable successor lists, whatever the compiler. `Limits.MayGrade` gives a presentation that the compiler accepts
  and whose moves are not decidable, with no relation environment.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Limits

open Mettapedia.Computability
open Mettapedia.GSLT
open Mettapedia.GSLT.ComputabilityClasses
open Mettapedia.GSLT.EnumerableSteps (referenceTheory)
open Mettapedia.GSLT.LanguageClasses (NoStepPremises successors_of_noStepPremises undecidable_steps)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence MayHosting)

/-! ## Computable data -/

section Data

variable {source target : GSLT.{0}} [Coded source.Term] [Coded target.Term]

/-- **The data of a weak correspondence are computable on codes**: a function computable on codes gives every source
term a related state, `related` and `shows` are decidable on codes, and `potential` is computable on codes. -/
structure ComputableData (C : WeakCorrespondence source target) : Prop where
  host : ∃ host : source.Term → target.Term, CodeComputable host ∧ ∀ a, C.related a (host a)
  related : DecidableOnCodes C.related
  shows : DecidableOnCodes C.shows
  potential : CodeComputable₂ C.potential

/-- **A weak correspondence with computable data, into a target with computable successor lists, decides its
source.** -/
theorem ComputableData.decidableSteps {C : WeakCorrespondence source target} (data : ComputableData C)
    (successors : ComputableSuccessors target) : DecidableSteps source := by
  obtain ⟨host, hostComputable, hosted⟩ := data.host
  exact decidableSteps_of_weak C successors hostComputable hosted data.related data.shows data.potential

/-- **A source with undecidable steps has no weak correspondence with computable data** into a target with
computable successor lists. -/
theorem not_computableData (undecidable : ¬ DecidableSteps source) (successors : ComputableSuccessors target)
    (C : WeakCorrespondence source target) : ¬ ComputableData C := fun data =>
  undecidable (data.decidableSteps successors)

/-- **The strict case.** A strict weak correspondence from a source with undecidable steps into a target with
computable successor lists, with related states given by a function computable on codes, has a `shows` that is not
decidable on codes. -/
theorem strict_shows_not_decidable (undecidable : ¬ DecidableSteps source) (successors : ComputableSuccessors target)
    (C : WeakCorrespondence source target) (strict : Strict C) {host : source.Term → target.Term}
    (hostComputable : CodeComputable host) (hosted : ∀ a, C.related a (host a)) : ¬ DecidableOnCodes C.shows :=
  fun shows => undecidable (decidableSteps_of_strict C strict successors hostComputable hosted shows)

end Data

/-! ## The language of `undecidable_steps` -/

/-- **The language of `LanguageClasses.undecidable_steps`.** -/
noncomputable def undecidableLanguage : LanguageDef.Source := Classical.choose undecidable_steps

/-- Its reference steps are not decidable on codes. -/
theorem undecidableLanguage_steps : ¬ DecidableSteps (referenceTheory RelationEnv.empty undecidableLanguage) :=
  Classical.choose_spec undecidable_steps

/-- **The language of `undecidable_steps` has no hosting with computable data on any target with computable successor
lists.** -/
theorem undecidableLanguage_unhosted (target : GSLT.{0}) [Coded target.Term] (successors : ComputableSuccessors target)
    (C : WeakCorrespondence (referenceTheory RelationEnv.empty undecidableLanguage) target) : ¬ ComputableData C :=
  not_computableData undecidableLanguage_steps successors C

/-- **The strict case**: a strict hosting of the language of `undecidable_steps` on a target with computable
successor lists, with related states given by a function computable on codes, has a `shows` that is not decidable on
codes. -/
theorem undecidableLanguage_strict_unhosted (target : GSLT.{0}) [Coded target.Term]
    (successors : ComputableSuccessors target)
    (C : WeakCorrespondence (referenceTheory RelationEnv.empty undecidableLanguage) target) (strict : Strict C)
    {host : Pattern → target.Term} (hostComputable : CodeComputable host) (hosted : ∀ a, C.related a (host a)) :
    ¬ DecidableOnCodes C.shows :=
  strict_shows_not_decidable undecidableLanguage_steps successors C strict hostComputable hosted

/-! ## On the step of a program without step premises -/

/-- The empty relation environment is computable on codes. -/
theorem empty_tuples_computable : CodeComputable₂ RelationEnv.empty.tuples :=
  CodeComputable.const ([] : List (List Pattern))

/-- **No hosting with computable data of the language of `undecidable_steps` on the reference step of a language
whose premises never ask the step**, under a relation environment computable on codes. -/
theorem noStepPremises_unhosted (relEnv : RelationEnv) (relations : CodeComputable₂ relEnv.tuples)
    (language : LanguageDef.Source) (quiet : NoStepPremises language)
    (C : WeakCorrespondence (referenceTheory RelationEnv.empty undecidableLanguage) (referenceTheory relEnv language)) :
    ¬ ComputableData C :=
  undecidableLanguage_unhosted _ (successors_of_noStepPremises relEnv relations language quiet) C

/-- The strict case of `noStepPremises_unhosted`. -/
theorem noStepPremises_strict_unhosted (relEnv : RelationEnv) (relations : CodeComputable₂ relEnv.tuples)
    (language : LanguageDef.Source) (quiet : NoStepPremises language)
    (C : WeakCorrespondence (referenceTheory RelationEnv.empty undecidableLanguage) (referenceTheory relEnv language))
    (strict : Strict C) {host : Pattern → Pattern} (hostComputable : CodeComputable host)
    (hosted : ∀ a, C.related a (host a)) : ¬ DecidableOnCodes C.shows :=
  undecidableLanguage_strict_unhosted _ (successors_of_noStepPremises relEnv relations language quiet) C strict
    hostComputable hosted

/-- `A ~> B`: a ground first-order rewrite, with no premise. -/
def groundRule : RewriteRule where
  name := "ground"
  typeContext := []
  premises := []
  left := .apply "A" []
  right := .apply "B" []

/-- **A finite ground first-order program**: the one rewrite `A ~> B`. -/
def groundProgram : LanguageDef.Source where
  name := "Ground"
  types := ["Term"]
  terms := [{ label := "A", category := "Term", params := [], syntaxPattern := [] },
            { label := "B", category := "Term", params := [], syntaxPattern := [] }]
  equations := []
  rewrites := [groundRule]

/-- Its premises never ask the step. -/
theorem groundProgram_noStepPremises : NoStepPremises groundProgram := by
  intro rule member premise inside
  simp only [groundProgram, List.mem_singleton] at member
  subst member
  simp [groundRule] at inside

/-- **Its reference step is finitely branching with computable successor lists.** -/
theorem groundProgram_successors : ComputableSuccessors (referenceTheory RelationEnv.empty groundProgram) :=
  successors_of_noStepPremises RelationEnv.empty empty_tuples_computable groundProgram groundProgram_noStepPremises

/-- **No hosting with computable data of the language of `undecidable_steps` on the step of the ground program.** -/
theorem ground_unhosted
    (C : WeakCorrespondence (referenceTheory RelationEnv.empty undecidableLanguage)
      (referenceTheory RelationEnv.empty groundProgram)) : ¬ ComputableData C :=
  undecidableLanguage_unhosted _ groundProgram_successors C

/-! ## The may grade is needed -/

section MayGrade

open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module ApplicationPolicy)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (programSystem)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.GSLT.Compilation.Hosting.DemandRun (runProgram)
open DemandRules (premiseRelations)
open QueryPremises (DataRows)
open TypedEquations (ObjectMove)

/-- **Object terms are coded by their patterns.** The instance is scoped to `Hosting.Limits`: the computability
statements here are relative to this coding. -/
scoped instance objectSystemCoded (env : RelationEnv) (language : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr) :
    Coded (equalityGSLT (ObjectTerm language bound type) (ObjectMove env language bound type)).Term :=
  ⟨fun (s : ObjectTerm language bound type) => code s.1⟩

variable {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
  {policy : ApplicationPolicy} {out : ModuleProgram.Output type}

/-- **The may grade is needed.** A presentation that `ModuleProgram.compileAt` accepts is hosted in the may sense by
the run of its clauses, at every context with no variable of a collection type (`DemandRoute.compileAt_may`). When the
moves of its object terms are not decidable on codes, no weak correspondence with computable data carries them into
any target with computable successor lists. -/
theorem may_grade_necessary (emitted : ModuleProgram.compileAt library m type supply policy = .ok out)
    (env : RelationEnv) (envRows : out.entry.SortedRows env) (data : DataRows env out.entry.language)
    {bound : List TypeExpr} (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (O : Type) [DecidableEq O] [Infinite O]
    (undecidable : ¬ DecidableSteps (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
      (ObjectMove env out.entry.language.eraseBinderMetadata bound type))) :
    Nonempty (MayHosting
        (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
          (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
        (programSystem O (runProgram (premiseRelations env out.entry.language.eraseBinderMetadata) out.clauses
          EquationRules.moves))) ∧
      ∀ (target : GSLT.{0}) [Coded target.Term], ComputableSuccessors target →
        ∀ C : WeakCorrespondence
          (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
            (ObjectMove env out.entry.language.eraseBinderMetadata bound type)) target,
          ¬ ComputableData C :=
  ⟨⟨DemandRoute.compileAt_may (O := O) emitted env envRows data legal⟩,
    fun _ _ successors C => not_computableData undecidable successors C⟩

end MayGrade

#print axioms ComputableData.decidableSteps
#print axioms not_computableData
#print axioms strict_shows_not_decidable
#print axioms undecidableLanguage_unhosted
#print axioms undecidableLanguage_strict_unhosted
#print axioms noStepPremises_unhosted
#print axioms noStepPremises_strict_unhosted
#print axioms groundProgram_successors
#print axioms ground_unhosted
#print axioms may_grade_necessary

end Mettapedia.GSLT.Compilation.Hosting.Limits
