import Mettapedia.GSLT.Compilation.Uniform.TypedEquations
import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi
import Mettapedia.GSLT.Compilation.Uniform.CoreDeclarations
import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-!
# The compiled run of π modulo its equations, its restriction exchange under its binding declaration

π's restriction exchange `ν x0. ν x1. P = ν x1. ν x0. P` relates two terms that differ in which binder each reference
of `P` names. Elaboration keeps its binder names and gives it no binding declaration, so its canonical presentation,
whose binders carry no display names, reads it by the capture convention: its two sides are one pattern, and the
exchange relates a process only to itself. The core of π reads a binding declaration for every row from its binder
names (`piCore`); the exchange's gives `P` its two binders as `#0, #1` on the left and as `#1, #0` on the right.

* **The declarations of the core rows.** The canonical form of a row's declaration
  (`CoreDeclarations.canonicalDeclaration`) is none when the declaration is the capture convention. The core gives
  every row of π a declaration, and every one but the exchange's is the capture convention, scope extrusion's among
  them: it gives `P` its binder on both sides and `rest` none. So only the exchange keeps its declaration
  (`piCore_canonical`).
* **The presentation.** `withCoreDeclarations pi piCore` is π whose equations carry the canonical declarations of
  their core rows. Its canonical presentation (`piDeclaredCanonical`) has π's grammar and rules, carries the swap on
  the exchange and no declaration elsewhere (`piDeclaredCanonical_declarations`), types its redexes at the processes,
  reads its eight equations plainly, the exchange under its declaration, and compiles. The binders of π bind names, so
  the contexts with no variable of a collection type are closed under them.
* **The theorem** (`pi_compiledGSLT`). In every context with no variable of a collection type, a move of the compiled
  run from the row of a process is exactly a move of the sorted GSLT, a sorted step or a sorted equation step either
  way, to the row of a process; and the run reaches the row of a process `t` from the row of a process `s` exactly
  when the rewrites of the sorted GSLT reach from `s` a process equivalent to `t` modulo the eight equations. The same
  holds of the compiler's output (`pi_compile`), and on the transform step the run of that output corresponds to the
  sorted GSLT (`pi_transformStep`). The controls (`DeclaredExchangeControls`) run the exchange followed by a
  communication, and move `ν x. ν y. y<x>` to `ν x. ν y. x<y>`, which the run of the capture convention never reaches.
-/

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
open TypedCorrespondenceProcessCalculi (pi typesRedexesOn_proc)
open CoreDeclarations (withCoreDeclarations canonicalDeclaration)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## The core of π and the declarations of its rows -/

/-- **π's core**: its rows, each with the binding declaration its binder names give. -/
def piCore : LanguageDef := module_language_view% (pi.toCore.toOption.map (·.language))

theorem piCore_reduced : pi.toCore.toOption.map (·.language) = some piCore := by decide_cbv

/-- **The canonical declarations of π's core rows**: the core gives every row a declaration, and every one but the
exchange's is the capture convention, so only the exchange keeps its declaration. -/
theorem piCore_canonical : ∀ e ∈ piCore.equations, e.bindings.isSome = true ∧
    canonicalDeclaration e = if e.name = "RestrictionExchange@0" then e.bindings else none := by
  decide_cbv

/-! ## π with the declarations of its core rows -/

/-- **The canonical presentation of π with the declarations of its core rows**, the one the compiler reads
(`EquationRules.compile`): the equations carry the canonical declarations of their core rows
(`CoreDeclarations.withCoreDeclarations`), and the binders no display names. -/
def piDeclaredCanonical : LanguageDef :=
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

theorem piDeclaredCanonical_valid : piDeclaredCanonical.validate = [] := by decide_cbv

theorem piDeclaredCanonical_choice : CollectionChoiceDeterministic piDeclaredCanonical :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem piDeclaredCanonical_aligned : ReferenceProfile piDeclaredCanonical := by
  unfold ReferenceProfile
  decide +kernel

/-- **π types its redexes at the processes**: `Comm` and `ParCong` are bags typed at `Proc`, and `ResCong` is headed
by the restriction, its premise typed under the restriction's binder. -/
theorem piDeclaredCanonical_typesRedexesOn :
    TypesRedexesOn [] piDeclaredCanonical FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty)
      {procSort} :=
  typesRedexesOn_proc piDeclaredCanonical_valid (by decide +kernel) (by decide_cbv) (by decide_cbv)

/-- **The eight equations are read plainly**: premise-free, with distinct names, the same rests and the same names on
both sides; the exchange under its declaration, the others by the capture convention. -/
theorem piDeclaredCanonical_readPlainly : ∀ e ∈ piDeclaredCanonical.equations, EquationReadPlainly e := by decide_cbv

/-- **The binders of π are of no collection type**: a restriction and an input bind a name. -/
theorem piDeclaredCanonical_bindersClosed :
    BindersClosed piDeclaredCanonical procSort (collectionFreeContexts FreeTypeContext.empty) :=
  bindersClosed_collectionFree (by decide_cbv)

theorem piDeclaredCanonical_compiles : ∃ program, clausesOf piDeclaredCanonical [] = .ok program := by
  have compiles : (clausesOf piDeclaredCanonical []).isOk = true := by decide +kernel
  cases outcome : clausesOf piDeclaredCanonical [] with
  | ok program => exact ⟨program, rfl⟩
  | error _ => rw [outcome] at compiles; cases compiles

/-! ## The compiled run is the sorted GSLT -/

/-- **The compiled run of π, its restriction exchange under its declaration, is its sorted GSLT at the processes.**
π compiles with its eight equations, the exchange read under the declaration its core computes; in every context with
no variable of a collection type, a move of the compiled run from the row of a process is exactly a move of the sorted
GSLT, a sorted step or a sorted equation step either way, to the row of a process; and the run reaches the row of a
process `t` from the row of a process `s` exactly when the rewrites of the sorted GSLT reach from `s` a process
equivalent to `t` modulo its equations. -/
theorem pi_compiledGSLT : ∃ program, clausesOf piDeclaredCanonical [] = .ok program ∧
    ∀ {bound : List TypeExpr}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      (∀ (s : ObjectTerm piDeclaredCanonical bound procSort) (w : Expr),
        Moves (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves (placeRow bound procSort s.1) w ↔
          ∃ t : ObjectTerm piDeclaredCanonical bound procSort, w = placeRow bound procSort t.1 ∧
            ObjectMove RelationEnv.empty piDeclaredCanonical bound procSort s t) ∧
      ∀ s t : ObjectTerm piDeclaredCanonical bound procSort,
        Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves)
            (placeRow bound procSort s.1) (placeRow bound procSort t.1) ↔
          ∃ u, Relation.ReflTransGen
              (objectGSLT (engineBasePremises RelationEnv.empty) piDeclaredCanonical bound procSort).Step s u ∧
            (objectEquations (engineBasePremises RelationEnv.empty) piDeclaredCanonical bound procSort).r u t := by
  obtain ⟨program, computed⟩ := piDeclaredCanonical_compiles
  exact ⟨program, computed, fun inContext =>
    ⟨fun _ _ => compiledMove_iff (signatures := []) piDeclaredCanonical_valid piDeclaredCanonical_choice
        piDeclaredCanonical_aligned (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _)
        piDeclaredCanonical_typesRedexesOn (onObjects_of_readPlainly piDeclaredCanonical_readPlainly)
        (suppliesChoices_of_readPlainly piDeclaredCanonical_readPlainly []) computed inContext (Set.mem_singleton _)
        piDeclaredCanonical_bindersClosed,
      fun _ _ => compiledReach_iff (signatures := []) piDeclaredCanonical_valid piDeclaredCanonical_choice
        piDeclaredCanonical_aligned (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _)
        piDeclaredCanonical_typesRedexesOn (onObjects_of_readPlainly piDeclaredCanonical_readPlainly)
        (suppliesChoices_of_readPlainly piDeclaredCanonical_readPlainly []) computed inContext (Set.mem_singleton _)
        piDeclaredCanonical_bindersClosed⟩⟩

/-- **The compiler's output for π with the declarations of its core rows is the run of a program whose moves are the
sorted GSLT's**: `EquationRules.compile` reads the canonical presentation, and its output is the run of the program of
`pi_compiledGSLT`. -/
theorem pi_compile : ∃ program, EquationRules.compile (withCoreDeclarations pi piCore) [] =
      .ok (runRules program moves) ∧
    ∀ {bound : List TypeExpr}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      (∀ (s : ObjectTerm piDeclaredCanonical bound procSort) (w : Expr),
        Moves (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves (placeRow bound procSort s.1) w ↔
          ∃ t : ObjectTerm piDeclaredCanonical bound procSort, w = placeRow bound procSort t.1 ∧
            ObjectMove RelationEnv.empty piDeclaredCanonical bound procSort s t) ∧
      ∀ s t : ObjectTerm piDeclaredCanonical bound procSort,
        Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves)
            (placeRow bound procSort s.1) (placeRow bound procSort t.1) ↔
          ∃ u, Relation.ReflTransGen
              (objectGSLT (engineBasePremises RelationEnv.empty) piDeclaredCanonical bound procSort).Step s u ∧
            (objectEquations (engineBasePremises RelationEnv.empty) piDeclaredCanonical bound procSort).r u t := by
  obtain ⟨program, computed, compiled⟩ := pi_compiledGSLT
  refine ⟨program, ?_, compiled⟩
  rw [EquationRules.compile_eq, coreDeclarations_canonical, computed]
  rfl

/-- **On the transform step, the run of the compiler's output is the sorted GSLT of π at the processes.** In every
context with no variable of a collection type, the processes moving by sorted steps and sorted equation steps either
way correspond to the program system of the rules the compiler outputs, a process related to the states of the run
at its row. -/
theorem pi_transformStep (O : Type) [DecidableEq O] [Infinite O] :
    ∃ rules, EquationRules.compile (withCoreDeclarations pi piCore) [] = .ok rules ∧
      ∀ {bound : List TypeExpr}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
        Nonempty (OperationalCorrespondence
          (equalityGSLT (ObjectTerm piDeclaredCanonical bound procSort)
            (ObjectMove RelationEnv.empty piDeclaredCanonical bound procSort))
          (programSystem O (specialized rows (relationGraph (premiseRelations RelationEnv.empty piDeclaredCanonical))
            {ρ | ρ ∈ rules}))) := by
  obtain ⟨program, computed⟩ := piDeclaredCanonical_compiles
  refine ⟨runRules program moves, by rw [EquationRules.compile_eq, coreDeclarations_canonical, computed]; rfl,
    fun inContext => ⟨?_⟩⟩
  exact objectMoveCorrespondence (signatures := []) piDeclaredCanonical_valid piDeclaredCanonical_choice
    piDeclaredCanonical_aligned (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _)
    piDeclaredCanonical_typesRedexesOn (onObjects_of_readPlainly piDeclaredCanonical_readPlainly)
    (suppliesChoices_of_readPlainly piDeclaredCanonical_readPlainly []) computed inContext (Set.mem_singleton _)
    piDeclaredCanonical_bindersClosed

end Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus
