module

public import Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT
public import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.Corpus.Pi
public meta import Mettapedia.GSLT.Corpus.Pi

/-!
# The compiled run of π modulo its equations, its restriction exchange under its binding declaration

π's restriction exchange `ν x0. ν x1. P = ν x1. ν x0. P` relates two terms that differ in which binder each reference
of `P` names. Its two sides, binder names erased, are one pattern, so read by the capture convention, as a row without
a declaration is, the exchange relates a process only to itself. The core of π reads a binding declaration for every row
from its binder names (`piCore`); the exchange's gives `P` its two binders as `#0, #1` on the left and as `#1, #0` on
the right, and elaboration gives the exchange that declaration (`ElaboratedRows.elaborate_declarations`).

* **The declarations of the core rows.** The canonical form of a row's declaration
  (`CaptureBindingSpec.canonicalDeclaration`) is none when the declaration is the capture convention. The core gives
  every row of π a declaration, and every one but the exchange's is the capture convention, scope extrusion's among
  them: it gives `P` its binder on both sides and `rest` none. So only the exchange keeps its declaration
  (`piCore_canonical`).
* **The presentation.** `withCoreDeclarations pi piCore` is π whose equations carry the canonical declarations of
  their core rows. Its canonical presentation (`piDeclaredCanonical`) has π's grammar and rules and carries the swap on
  the exchange and no declaration elsewhere (`piDeclaredCanonical_declarations`).
* **The theorem** (`pi_compiledGSLT`), a corollary of the checks (`CompiledGSLT.compile_correct`): the canonical
  presentation passes them at the processes. In every context with no variable of a collection type, a move of the
  compiled run from the row of a process is exactly a move of the sorted GSLT, a sorted step or a sorted equation step
  either way, to the row of a process; the run reaches the row of a process `t` from the row of a process `s` exactly
  when the rewrites of the sorted GSLT reach from `s` a process equivalent to `t` modulo the eight equations; and on
  the transform step the run of the compiler's output corresponds to the sorted GSLT. Elaboration emits these
  declarations, so `withCoreDeclarations pi piCore` is `pi` (`ElaboratedRows.withCoreDeclarations_elaborate`) and the
  statement is one about `pi` itself. The controls
  (`DeclaredExchangeControls`) run the exchange followed by a communication, and move `ν x. ν y. y<x>` to
  `ν x. ν y. x<y>`, which the run of the capture convention never reaches.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (readsRaw)
open Mettapedia.GSLT.IndexedOperational (OperationalCorrespondence)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (relationGraph
  programSystem specialized rows)
open DemandTransformation (Moves runRules)
open DemandRules (premiseRelations)
open EquationRules (clausesOf moves placeRow)
open TypedEquations
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open TypedCorrespondenceModules (procSort)
open Mettapedia.GSLT.Corpus (pi)
open CompiledGSLT (RunsAsSortedGSLT compile_correct)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (withCoreDeclarations)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (canonicalDeclaration)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## The core of π and the declarations of its rows -/

/-- **π's core**: its rows, each with the binding declaration its binder names give. -/
def piCore : LanguageDef.Source := module_language_view% (pi.toCore.toOption.map (·.language))

theorem piCore_reduced : pi.toCore.toOption.map (·.language) = some piCore := by decide_cbv

/-- **The canonical declarations of π's core rows**: the core gives every row a declaration, and every one but the
exchange's is the capture convention, so only the exchange keeps its declaration. -/
theorem piCore_canonical : ∀ e ∈ piCore.equations, e.bindings.isSome = true ∧
    canonicalDeclaration (orientedRule e .forward) = if e.name = "RestrictionExchange@0" then e.bindings else none := by
  decide_cbv

/-! ## π with the declarations of its core rows -/

/-- **The canonical presentation of π with the declarations of its core rows**, the one the compiler reads
(`EquationRules.compile`): the equations carry the canonical declarations of their core rows
(`CoreReduction.withCoreDeclarations`), and the binders no display names. -/
def piDeclaredCanonical : LanguageDef.Source :=
  module_language_view% (some (withCoreDeclarations pi piCore).eraseBinderMetadata)

theorem coreDeclarations_canonical : (withCoreDeclarations pi piCore).eraseBinderMetadata = piDeclaredCanonical := by
  decide_cbv

/-- **The canonical presentation has π's grammar and rules.** -/
theorem piDeclaredCanonical_authored :
    piDeclaredCanonical.terms = pi.terms ∧ piDeclaredCanonical.rewrites = pi.rewrites := by
  decide +kernel

/-- **The exchange carries the swap of its two binders, and the other equations no declaration.** The exchange's two
sides are one pattern, `PiNu (λ. PiNu (λ. P))`; its declaration gives `P` its binders as `#0, #1` on the left and as
`#1, #0` on the right; it is read under its declaration in both orientations. -/
theorem piDeclaredCanonical_declarations : ∀ e ∈ piDeclaredCanonical.equations,
    (e.name = "RestrictionExchange@0" → e.left = e.right ∧ readsRaw e = false ∧
      EquationRules.orientationDeclaredReads e .forward = true ∧
      EquationRules.orientationDeclaredReads e .reverse = true ∧
      e.bindings = some
        { dependencies := [("P", [.base "Name", .base "Name"])],
          occurrences := [⟨"P", .left, [0, 0, 0, 0], [.bvar 0, .bvar 1]⟩,
            ⟨"P", .right, [0, 0, 0, 0], [.bvar 1, .bvar 0]⟩] }) ∧
    (e.name ≠ "RestrictionExchange@0" → e.bindings = none) := by
  decide_cbv

/-! ## The compiled run is the sorted GSLT -/

/-- **The compiled run of π, its restriction exchange under its declaration, is its sorted GSLT at the processes**, a
corollary of the checks (`CompiledGSLT.compile_correct`): the compiler reads the canonical presentation of π with the
declarations of its core rows (`coreDeclarations_canonical`), which passes the checks at `Proc`. -/
theorem pi_compiledGSLT :
    RunsAsSortedGSLT RelationEnv.empty (withCoreDeclarations pi piCore) piDeclaredCanonical procSort [] :=
  compile_correct coreDeclarations_canonical (by decide_cbv) (empty_rows _ _) (EquationRules.Controls.empty_dataRows _)

end Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus
