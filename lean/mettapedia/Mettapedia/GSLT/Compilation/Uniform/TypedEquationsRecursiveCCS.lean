module

public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi
public import Mettapedia.GSLT.Corpus.CCSRec
public meta import Mettapedia.GSLT.Corpus.CCSRec

/-!
# The compiled run modulo the equations: CCS with recursion

CCS with recursion (`CCSRec.module`, read as `Corpus.ccsRec`) calls process constants: a call `K(A)` reacts as a
summand of the body of `K` at the arguments `A` does, the body a row of the relation `Body` the rules query, whose
signature elaboration infers (`Corpus.ccsRecSignatures`). Read by the capture convention, as a row without a
declaration is, the restriction exchange `ν x0. ν x1. P = ν x1. ν x0. P` relates a process only to itself: its erased
sides are one pattern. Its core reads a declaration for every row from its
binder names (`ccsRecCore`); every one but the exchange's is the capture convention, so with the canonical declarations
of its core rows (`CoreReduction.withCoreDeclarations`) only the exchange carries one, the swap of the two binders of
`P` (`ccsRecDeclaredCanonical_declarations`). That presentation has the authored grammar and rules
(`ccsRecDeclaredCanonical_authored`, `ccsRec_step_iff`) and passes the checks at the processes against the signature
of `Body`.

* **The theorem** (`ccsRec_compiledGSLT`), a corollary of the checks (`CompiledGSLT.compile_correct`). For every
  relation environment that offers rows of the argument sorts of `Body` and answers requests of data with data, in every
  context with no variable of a collection type, the compiled run moves from the row of a process exactly as the sorted
  GSLT does, its calls answered by the environment, and reaches exactly what the sorted GSLT reaches modulo the four
  equations, the exchange read as the swap of the two binders. The controls of the exchange are in
  `DeclaredCalculiControls`.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.TypedEquationsRecursiveCCS

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope readsRaw)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open DemandTransformation (Moves runRules)
open DemandRules (premiseRelations)
open EquationRules (clausesOf moves placeRow)
open QueryPremises (DataRows)
open TypedEquations
open TypedCorrespondenceModules (procSort)
open TypedEquationsProcessCalculi (step_iff_of_rewrites)
open Mettapedia.GSLT.Corpus (ccsRec ccsRecSignatures)
open CompiledGSLT (RunsAsSortedGSLT compile_correct rowSorted_of_terms)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (withCoreDeclarations)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (canonicalDeclaration)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## The authored calculus -/

theorem ccsRec_aligned : ReferenceProfile ccsRec := by
  unfold ReferenceProfile
  decide +kernel

/-! ## With the declarations of its core rows -/

/-- **The core of CCS with recursion**: its rows, each with the binding declaration its binder names give. -/
def ccsRecCore : LanguageDef.Source := module_language_view% (ccsRec.toCore.toOption.map (·.language))

theorem ccsRecCore_reduced : ccsRec.toCore.toOption.map (·.language) = some ccsRecCore := by decide_cbv

/-- **The canonical declarations of the core rows of CCS with recursion**: the core gives every row a declaration, and
every one but the exchange's is the capture convention, so only the exchange keeps its declaration. -/
theorem ccsRecCore_canonical : ∀ e ∈ ccsRecCore.equations, e.bindings.isSome = true ∧
    canonicalDeclaration (orientedRule e .forward) = if e.name = "RestrictionExchange@0" then e.bindings else none := by
  decide_cbv

/-- **The canonical presentation of CCS with recursion, its equations carrying the declarations of its core rows**,
the one the compiler reads (`EquationRules.compile`): each equation carries the canonical declaration of its core row
(`CoreReduction.withCoreDeclarations`), and the binders no display names. -/
def ccsRecDeclaredCanonical : LanguageDef.Source :=
  module_language_view% (some (withCoreDeclarations ccsRec ccsRecCore).eraseBinderMetadata)

theorem ccsRec_coreDeclarations_canonical :
    (withCoreDeclarations ccsRec ccsRecCore).eraseBinderMetadata = ccsRecDeclaredCanonical := by
  decide_cbv

/-- **The canonical presentation has the authored grammar and rules.** -/
theorem ccsRecDeclaredCanonical_authored :
    ccsRecDeclaredCanonical.terms = ccsRec.terms ∧ ccsRecDeclaredCanonical.rewrites = ccsRec.rewrites := by
  decide +kernel

/-- **The reference steps of CCS with recursion are those of the presentation the compiler reads**, in every relation
environment: it has the same rules. -/
theorem ccsRec_step_iff (relEnv : RelationEnv) {source target : Pattern} :
    Step relEnv ccsRec source target ↔ Step relEnv ccsRecDeclaredCanonical source target :=
  step_iff_of_rewrites relEnv ccsRecDeclaredCanonical_authored.2.symm ccsRec_aligned

/-- **The exchange carries the swap of its two binders, and the other equations no declaration.** The exchange's two
sides are one pattern, `CNu (λ. CNu (λ. P))`; its declaration gives `P` its binders as `#0, #1` on the left and as
`#1, #0` on the right (`TotalityControls.exchangeDeclaration`); it is read under its declaration in both
orientations. -/
theorem ccsRecDeclaredCanonical_declarations : ∀ e ∈ ccsRecDeclaredCanonical.equations,
    (e.name = "RestrictionExchange@0" → e.left = e.right ∧ readsRaw e = false ∧
      EquationRules.orientationDeclaredReads e .forward = true ∧
      EquationRules.orientationDeclaredReads e .reverse = true ∧
      e.bindings = some TotalityControls.exchangeDeclaration) ∧
    (e.name ≠ "RestrictionExchange@0" → e.bindings = none) := by
  decide_cbv

/-- **The compiled run of CCS with recursion, its restriction exchange under its declaration, is its sorted GSLT at the
processes**, a corollary of the checks (`CompiledGSLT.compile_correct`): the compiler reads the canonical presentation
with the declarations of its core rows (`ccsRec_coreDeclarations_canonical`), which passes the checks at `Proc` against
the signature of `Body`. For every relation environment offering rows of the argument sorts of `Body` and answering
requests of data with data, the calls are answered by the environment. -/
theorem ccsRec_compiledGSLT (relEnv : RelationEnv)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? ccsRecSignatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted ccsRec FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv ccsRec) :
    RunsAsSortedGSLT relEnv (withCoreDeclarations ccsRec ccsRecCore) ccsRecDeclaredCanonical procSort [] :=
  compile_correct ccsRec_coreDeclarations_canonical (by decide_cbv)
    (fun declared member => rowSorted_of_terms (source := ccsRec) (target := withCoreDeclarations ccsRec ccsRecCore) rfl
      (envRows declared member)) dataRows

end Mettapedia.GSLT.Compilation.Uniform.TypedEquationsRecursiveCCS
