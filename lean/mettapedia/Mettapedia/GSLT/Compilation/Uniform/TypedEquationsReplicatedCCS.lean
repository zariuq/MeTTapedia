module

public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi
public import Mettapedia.GSLT.Corpus.CCSRep
public meta import Mettapedia.GSLT.Corpus.CCSRep

@[expose] public section

/-!
# The compiled run modulo the equations: CCS with replication

CCS with replication (`CCSRep.module`) adds to CCS the replication `!P` and its laws: `!P = {P, !P}`, `!0 = 0`,
`!!P = !P`, `!{P, Q} = {!P, !Q}` and `{!P, !P} = !P`. Read by the capture convention, as a row without a declaration
is, the restriction exchange `ν x0. ν x1. P = ν x1. ν x0. P` relates a process only to itself: its erased sides are one
pattern. Its core reads a declaration for every row from its binder
names (`ccsRepCore`); every one but the exchange's is the capture convention, so with the canonical declarations of its
core rows (`CoreReduction.withCoreDeclarations`) only the exchange carries one, the swap of the two binders of `P`
(`ccsRepDeclaredCanonical_declarations`). That presentation has the authored grammar and rules
(`ccsRepDeclaredCanonical_authored`, `ccsRep_step_iff`) and passes the checks at the processes.

* **The theorem** (`ccsRep_compiledGSLT`), a corollary of the checks (`CompiledGSLT.compile_correct`). In every context
  with no variable of a collection type, the compiled run moves from the row of a process exactly as the sorted GSLT
  does, and reaches exactly what the sorted GSLT reaches modulo the nine equations, the exchange read as the swap of
  the two binders. The controls of the exchange are in `DeclaredCalculiControls`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.TypedEquationsReplicatedCCS

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (readsRaw)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open DemandTransformation (Moves runRules)
open DemandRules (premiseRelations)
open EquationRules (clausesOf moves placeRow)
open TypedEquations
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open TypedCorrespondenceModules (procSort)
open Mettapedia.GSLT.Corpus (ccsRep)
open CompiledGSLT (RunsAsSortedGSLT compile_correct)
open TypedEquationsProcessCalculi (step_iff_of_rewrites)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (withCoreDeclarations)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (canonicalDeclaration)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## The authored calculus -/

theorem ccsRep_aligned : ReferenceProfile ccsRep := by
  unfold ReferenceProfile
  decide +kernel

/-! ## With the declarations of its core rows -/

/-- **The core of CCS with replication**: its rows, each with the binding declaration its binder names give. -/
def ccsRepCore : LanguageDef.Source := module_language_view% (ccsRep.toCore.toOption.map (·.language))

theorem ccsRepCore_reduced : ccsRep.toCore.toOption.map (·.language) = some ccsRepCore := by decide_cbv

/-- **The canonical declarations of the core rows of CCS with replication**: the core gives every row a declaration, and
every one but the exchange's is the capture convention, so only the exchange keeps its declaration. -/
theorem ccsRepCore_canonical : ∀ e ∈ ccsRepCore.equations, e.bindings.isSome = true ∧
    canonicalDeclaration (orientedRule e .forward) = if e.name = "RestrictionExchange@0" then e.bindings else none := by
  decide_cbv

/-- **The canonical presentation of CCS with replication, its equations carrying the declarations of its core rows**,
the one the compiler reads (`EquationRules.compile`): each equation carries the canonical declaration of its core row
(`CoreReduction.withCoreDeclarations`), and the binders no display names. -/
def ccsRepDeclaredCanonical : LanguageDef.Source :=
  module_language_view% (some (withCoreDeclarations ccsRep ccsRepCore).eraseBinderMetadata)

theorem ccsRep_coreDeclarations_canonical :
    (withCoreDeclarations ccsRep ccsRepCore).eraseBinderMetadata = ccsRepDeclaredCanonical := by
  decide_cbv

/-- **The canonical presentation has the authored grammar and rules.** -/
theorem ccsRepDeclaredCanonical_authored :
    ccsRepDeclaredCanonical.terms = ccsRep.terms ∧
      ccsRepDeclaredCanonical.rewrites = ccsRep.rewrites := by
  decide +kernel

/-- **The reference steps of CCS with replication are those of the presentation the compiler reads**, which has the same
rules. -/
theorem ccsRep_step_iff {source target : Pattern} :
    Step RelationEnv.empty ccsRep source target ↔
      Step RelationEnv.empty ccsRepDeclaredCanonical source target :=
  step_iff_of_rewrites RelationEnv.empty ccsRepDeclaredCanonical_authored.2.symm ccsRep_aligned

/-- **The exchange carries the swap of its two binders, and the other equations no declaration.** The exchange's two
sides are one pattern, a restriction of a restriction of `P`; its declaration gives `P` its binders as `#0, #1` on the
left and as `#1, #0` on the right (`TotalityControls.exchangeDeclaration`); it is read under its declaration in both
orientations. -/
theorem ccsRepDeclaredCanonical_declarations : ∀ e ∈ ccsRepDeclaredCanonical.equations,
    (e.name = "RestrictionExchange@0" → e.left = e.right ∧ readsRaw e = false ∧
      EquationRules.orientationDeclaredReads e .forward = true ∧
      EquationRules.orientationDeclaredReads e .reverse = true ∧
      e.bindings = some TotalityControls.exchangeDeclaration) ∧
    (e.name ≠ "RestrictionExchange@0" → e.bindings = none) := by
  decide_cbv

/-- **The compiled run of CCS with replication, the restriction exchange under its declaration, is the sorted GSLT at
the processes**, a corollary of the checks (`CompiledGSLT.compile_correct`): the compiler reads the canonical
presentation with the declarations of its core rows (`ccsRep_coreDeclarations_canonical`), which passes the checks at
`Proc`. -/
theorem ccsRep_compiledGSLT :
    RunsAsSortedGSLT RelationEnv.empty (withCoreDeclarations ccsRep ccsRepCore) ccsRepDeclaredCanonical procSort [] :=
  compile_correct ccsRep_coreDeclarations_canonical (by decide_cbv) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

end Mettapedia.GSLT.Compilation.Uniform.TypedEquationsReplicatedCCS
