module

public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi
public import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients
public meta import Mettapedia.GSLT.Corpus.AmbientComm
public meta import Mettapedia.GSLT.Corpus.AmbientNu

@[expose] public section

/-!
# The compiled run modulo the equations: mobile ambients

Mobile ambients with restriction (`AmbientNu`) and with communication besides (`AmbientComm`) restrict names, and
exchange two restrictions: `ν x0. ν x1. P = ν x1. ν x0. P`. Read by the capture convention, as a row without a
declaration is, the exchange relates a process only to itself: its erased sides are one pattern. The core of each
calculus reads a declaration for every row from its binder names
(`ambientCommCore`, `ambientNuCore`); every one but the exchange's is the capture convention, so with the canonical
declarations of its core rows (`CoreReduction.withCoreDeclarations`) only the exchange carries one, the swap of the
two binders of `P` (`ambientCommDeclaredCanonical_declarations`, `ambientNuDeclaredCanonical_declarations`). That
presentation has the authored grammar and rules, so it takes the authored reference steps (`ambientComm_step_iff`,
`ambientNu_step_iff`, by `TypedEquationsProcessCalculi.step_iff_of_rewrites`). The compiler refuses the authored
presentations, whose binders carry display names, at the exchange (`TypedCorrespondenceAmbients.ambientComm_refused`,
`TypedCorrespondenceAmbients.ambientNu_refused`).

* **The theorems** (`ambientComm_compiledGSLT`, `ambientNu_compiledGSLT`), corollaries of the checks
  (`CompiledGSLT.compile_correct`). Each presentation passes the checks at the processes, its equations read on object
  terms (restriction, its exchange under its declaration, scope extrusion, replication, the ambient boundary, and in
  `AmbientComm` the capability paths and prefixes). So, in every context with no variable of a collection type, the
  compiled run moves from the row of a process exactly as the sorted GSLT does, and reaches exactly what the sorted GSLT
  reaches modulo its equations, the exchange read as the swap of the two binders.

**Positive: scope extrusion enables an opening.** Over the name `a`, no step leaves `{ν x. open a. 0, a[0]}`; modulo
scope extrusion it is `ν x. {open a. 0, a[0]}`, which opens to `ν x. {0, 0}`, and the compiled run reaches its row
(`ambientComm_extrusion_opens`, `ambientNu_extrusion_opens`).

**Negative: an ambient is not opened by a different name.** Over the names `a` and `b`, no step leaves
`{open a. 0, b[0]}`, so every move of the run from its row is an equation move (`ambientComm_apartOpen_no_step`,
`ambientNu_apartOpen_no_step`). The controls of the exchange itself are in `DeclaredCalculiControls`.

**Step relation.** Like `TypedEquationsProcessCalculi`, this module uses `ReferenceStep.Fixed.Step` because the ambient
capability rules have nonlinear repeated channel variables in bags, outside linear-capture schematic agreement.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises rewriteAt mem_rewriteAt_iff_stepAt)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedEquationInstance SortedEquationContextStep
  representationCompatible_of_not_binder readsRaw)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (orientationScope)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open DemandTransformation (Moves runRules)
open DemandRules (premiseRelations)
open EquationRules (clausesOf moves placeRow)
open TypedEquations
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open TypedCorrespondenceModules (procSort nameSort)
open CompiledGSLT (RunsAsSortedGSLT compile_correct)
open TypesRedexesCheck (typesRedexesAt_of_check)
open TypedCorrespondenceAmbients (ambientComm_aligned ambientNu_aligned nameContext)
open Mettapedia.GSLT.Corpus (ambientComm ambientNu)
open TypedEquationsProcessCalculi (unmatched_rewriteAt congruences_rewriteAt no_sortedStep_of_rewriteAt
  step_iff_of_rewrites twoNames)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (withCoreDeclarations)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (canonicalDeclaration)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## The processes of the controls -/

/-- `0`. -/
def aZero : Pattern := .apply "AZero" []

/-- A parallel composition. -/
def aPar (elements : List Pattern) : Pattern := .collection .hashBag elements none

/-- A restriction. -/
def aNu (body : Pattern) : Pattern := .apply "ANu" [.lambda none body]

/-- `open a. 0`, with `a` the name `#index`. -/
def aOpen (index : Nat) : Pattern := .apply "AOpen" [.bvar index, aZero]

/-- `a[0]`, the empty ambient named `#index`. -/
def aAmb (index : Nat) : Pattern := .apply "AAmb" [.bvar index, aZero]

/-- `{ν x. open a. 0, a[0]}` over the name `a`: the opening under the restriction of `x`, the ambient outside it. -/
def openOutside : Pattern := aPar [aNu (aOpen 1), aAmb 0]

/-- `ν x. {open a. 0, a[0]}`: the ambient under the restriction of `x` too, `a` at `#1` there. -/
def openInside : Pattern := aNu (aPar [aOpen 1, aAmb 1])

/-- `ν x. {0, 0}`, the reduct of the opening. -/
def opened : Pattern := aNu (aPar [aZero, aZero])

/-- `{open a. 0, b[0]}` over the names `a` and `b`. -/
def apartOpen : Pattern := aPar [aOpen 1, aAmb 0]

/-! ## Mobile ambients with communication -/

/-- **The core of mobile ambients with communication**: its rows, each with the binding declaration its binder names
give. -/
def ambientCommCore : LanguageDef.Source := module_language_view% (ambientComm.toCore.toOption.map (·.language))

theorem ambientCommCore_reduced : ambientComm.toCore.toOption.map (·.language) = some ambientCommCore := by decide_cbv

/-- **The canonical declarations of the core rows of mobile ambients with communication**: the core gives every row a
declaration, and every one but the exchange's is the capture convention, so only the exchange keeps its declaration. -/
theorem ambientCommCore_canonical : ∀ e ∈ ambientCommCore.equations, e.bindings.isSome = true ∧
    canonicalDeclaration (orientedRule e .forward) = if e.name = "RestrictionExchange@0" then e.bindings else none := by
  decide_cbv

/-- **The canonical presentation of mobile ambients with communication, its equations carrying the declarations of its
core rows**, the one the compiler reads (`EquationRules.compile`): each equation carries the canonical declaration of
its core row (`CoreReduction.withCoreDeclarations`), and the binders no display names. -/
def ambientCommDeclaredCanonical : LanguageDef.Source :=
  module_language_view% (some (withCoreDeclarations ambientComm ambientCommCore).eraseBinderMetadata)

theorem ambientComm_coreDeclarations_canonical :
    (withCoreDeclarations ambientComm ambientCommCore).eraseBinderMetadata = ambientCommDeclaredCanonical := by
  decide_cbv

/-- **The canonical presentation has the authored grammar and rules.** -/
theorem ambientCommDeclaredCanonical_authored :
    ambientCommDeclaredCanonical.terms = ambientComm.terms ∧
      ambientCommDeclaredCanonical.rewrites = ambientComm.rewrites := by
  decide +kernel

/-- **The reference steps of mobile ambients with communication are those of the presentation the compiler reads**,
which has the same rules. -/
theorem ambientComm_step_iff {source target : Pattern} :
    Step RelationEnv.empty ambientComm source target ↔
      Step RelationEnv.empty ambientCommDeclaredCanonical source target :=
  step_iff_of_rewrites RelationEnv.empty ambientCommDeclaredCanonical_authored.2.symm ambientComm_aligned

/-- **The exchange carries the swap of its two binders, and the other equations no declaration.** The exchange's two
sides are one pattern, a restriction of a restriction of `P`; its declaration gives `P` its binders as `#0, #1` on the
left and as `#1, #0` on the right (`TotalityControls.exchangeDeclaration`); it is read under its declaration in both
orientations. -/
theorem ambientCommDeclaredCanonical_declarations : ∀ e ∈ ambientCommDeclaredCanonical.equations,
    (e.name = "RestrictionExchange@0" → e.left = e.right ∧ readsRaw e = false ∧
      EquationRules.orientationDeclaredReads e .forward = true ∧
      EquationRules.orientationDeclaredReads e .reverse = true ∧
      e.bindings = some TotalityControls.exchangeDeclaration) ∧
    (e.name ≠ "RestrictionExchange@0" → e.bindings = none) := by
  decide_cbv

/-- **The compiled run, the restriction exchange under its declaration, is the sorted GSLT at the processes**, a
corollary of the checks (`CompiledGSLT.compile_correct`): the compiler reads the canonical presentation with the
declarations of its core rows (`ambientComm_coreDeclarations_canonical`), which passes the checks at `Proc`. -/
theorem ambientComm_compiledGSLT :
    RunsAsSortedGSLT RelationEnv.empty (withCoreDeclarations ambientComm ambientCommCore) ambientCommDeclaredCanonical
      procSort [] :=
  compile_correct ambientComm_coreDeclarations_canonical (by decide_cbv) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **Positive: scope extrusion enables an opening.** Over the name `a`, no step leaves `{ν x. open a. 0, a[0]}`: the
opening is under the restriction of `x` and the ambient outside it. Modulo scope extrusion it is
`ν x. {open a. 0, a[0]}`, which opens to `ν x. {0, 0}`. The compiled run moves from the first row to the second by an
equation move and from there to the third by a step move, and reaches the third, as `ambientComm_compiledGSLT` states.
-/
theorem ambientComm_extrusion_opens : ∃ program, clausesOf ambientCommDeclaredCanonical [] = .ok program ∧
    (∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical FreeTypeContext.empty
      [nameSort] type openOutside t) ∧
    SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical [nameSort] procSort
      openOutside openInside ∧
    SortedStep (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical FreeTypeContext.empty [nameSort]
      procSort openInside opened ∧
    Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty ambientCommDeclaredCanonical) program moves)
      (placeRow [nameSort] procSort openOutside) (placeRow [nameSort] procSort opened) := by
  have outsideObject :
      OpenPatternWellSorted ambientCommDeclaredCanonical FreeTypeContext.empty [nameSort] procSort openOutside :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have insideObject :
      OpenPatternWellSorted ambientCommDeclaredCanonical FreeTypeContext.empty [nameSort] procSort openInside :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have openedObject :
      OpenPatternWellSorted ambientCommDeclaredCanonical FreeTypeContext.empty [nameSort] procSort opened :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have extruded :
      SortedEquationInstance (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical [nameSort] procSort
        openOutside openInside :=
    ⟨0, .oriented (equation := ambientCommDeclaredCanonical.equations[2]'(by decide +kernel)) (orientation := .forward)
      (scope := orientationScope ambientCommDeclaredCanonical
        (ambientCommDeclaredCanonical.equations[2]'(by decide +kernel)) .forward procSort)
      (initialBindings := [("rest", aPar [aAmb 0]), ("P", aOpen 1)])
      (finalBindings := [("rest", aPar [aAmb 0]), ("P", aOpen 1)]) (List.getElem_mem _) (by decide +kernel)
      outsideObject (by decide +kernel) (.nil _) (ruleTyping_of_check (by decide +kernel))
      (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩
  have extrusion :
      SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical [nameSort] procSort
        openOutside openInside :=
    .inContext .hole (.here outsideObject.1)
      (representationCompatible_of_not_binder _ (fun _ _ shape => Pattern.noConfusion shape)
        (fun _ _ _ shape => Pattern.noConfusion shape))
      (.inl extruded)
  have opening :
      SortedStep (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical FreeTypeContext.empty [nameSort]
        procSort openInside opened :=
    (TypesRedexesAt.step_iff_sortedStep (typesRedexesAt_of_check (by decide_cbv)) (by decide_cbv)
      (collectionChoiceDeterministic_of_check (by decide +kernel))
      (engineBasePremises_sorted (empty_rows ambientCommDeclaredCanonical _)
        (empty_builtinRows ambientCommDeclaredCanonical _))
      nameContext insideObject).mp ⟨2, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩
  have stuck :
      ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical fuel openOutside = [] := by
    have restricted : ∀ fuel,
        rewriteAt (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical fuel (aNu (aOpen 1)) = [] :=
      congruences_rewriteAt (stuck := [aOpen 1]) (by decide +kernel) (fun value inside => by
        simp only [List.mem_singleton] at inside
        subst inside
        exact unmatched_rewriteAt (by decide +kernel))
    have ambient :
        ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical fuel (aAmb 0) = [] :=
      congruences_rewriteAt (stuck := [aZero]) (by decide +kernel) (fun value inside => by
        simp only [List.mem_singleton] at inside
        subst inside
        exact unmatched_rewriteAt (by decide +kernel))
    exact congruences_rewriteAt (stuck := [aNu (aOpen 1), aAmb 0]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact restricted
      · exact ambient)
  obtain ⟨program, computed, -, compiled⟩ := ambientComm_compiledGSLT
  refine ⟨program, computed, fun _ _ => no_sortedStep_of_rewriteAt stuck, extrusion, opening,
    ((compiled nameContext).2.1 ⟨_, outsideObject⟩ ⟨_, openedObject⟩).mpr ⟨⟨_, openedObject⟩, .single ?_,
      Relation.EqvGen.refl _⟩⟩
  exact ⟨⟨_, insideObject⟩, ⟨_, openedObject⟩, Relation.EqvGen.rel _ _ extrusion, opening, Relation.EqvGen.refl _⟩

/-- **Negative: an ambient is not opened by a different name.** Over the names `a` and `b`, `{open a. 0, b[0]}` is a
process, and no sorted step at any sort leaves it. So every move of the compiled run from its row is an equation move.
-/
theorem ambientComm_apartOpen_no_step :
    OpenPatternWellSorted ambientCommDeclaredCanonical FreeTypeContext.empty [nameSort, nameSort] procSort apartOpen ∧
      (∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical FreeTypeContext.empty
        [nameSort, nameSort] type apartOpen t) ∧
      ∃ program, clausesOf ambientCommDeclaredCanonical [] = .ok program ∧
        ∀ w, Moves (premiseRelations RelationEnv.empty ambientCommDeclaredCanonical) program moves
            (placeRow [nameSort, nameSort] procSort apartOpen) w →
          ∃ t : ObjectTerm ambientCommDeclaredCanonical [nameSort, nameSort] procSort,
            w = placeRow [nameSort, nameSort] procSort t.1 ∧
            (SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical
                [nameSort, nameSort] procSort apartOpen t.1 ∨
              SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical
                [nameSort, nameSort] procSort t.1 apartOpen) := by
  have object :
      OpenPatternWellSorted ambientCommDeclaredCanonical FreeTypeContext.empty [nameSort, nameSort] procSort
        apartOpen :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have ambient :
      ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical fuel (aAmb 0) = [] :=
    congruences_rewriteAt (stuck := [aZero]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_singleton] at inside
      subst inside
      exact unmatched_rewriteAt (by decide +kernel))
  have stuck :
      ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical fuel apartOpen = [] :=
    congruences_rewriteAt (stuck := [aOpen 1, aAmb 0]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact unmatched_rewriteAt (by decide +kernel)
      · exact ambient)
  have noStep : ∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ambientCommDeclaredCanonical
      FreeTypeContext.empty [nameSort, nameSort] type apartOpen t := fun _ _ => no_sortedStep_of_rewriteAt stuck
  obtain ⟨program, computed, -, compiled⟩ := ambientComm_compiledGSLT
  refine ⟨object, noStep, program, computed, fun w moved => ?_⟩
  obtain ⟨t, rfl, stepped | equated⟩ := ((compiled twoNames).1 ⟨_, object⟩ w).mp moved
  · exact absurd stepped (noStep _ _)
  · exact ⟨t, rfl, equated⟩

/-! ## Mobile ambients with restriction -/

/-- **The core of mobile ambients with restriction**: its rows, each with the binding declaration its binder names give.
-/
def ambientNuCore : LanguageDef.Source := module_language_view% (ambientNu.toCore.toOption.map (·.language))

theorem ambientNuCore_reduced : ambientNu.toCore.toOption.map (·.language) = some ambientNuCore := by decide_cbv

/-- **The canonical declarations of the core rows of mobile ambients with restriction**: the core gives every row a
declaration, and every one but the exchange's is the capture convention, so only the exchange keeps its declaration. -/
theorem ambientNuCore_canonical : ∀ e ∈ ambientNuCore.equations, e.bindings.isSome = true ∧
    canonicalDeclaration (orientedRule e .forward) = if e.name = "RestrictionExchange@0" then e.bindings else none := by
  decide_cbv

/-- **The canonical presentation of mobile ambients with restriction, its equations carrying the declarations of its
core rows**, the one the compiler reads (`EquationRules.compile`): each equation carries the canonical declaration of
its core row (`CoreReduction.withCoreDeclarations`), and the binders no display names. -/
def ambientNuDeclaredCanonical : LanguageDef.Source :=
  module_language_view% (some (withCoreDeclarations ambientNu ambientNuCore).eraseBinderMetadata)

theorem ambientNu_coreDeclarations_canonical :
    (withCoreDeclarations ambientNu ambientNuCore).eraseBinderMetadata = ambientNuDeclaredCanonical := by
  decide_cbv

/-- **The canonical presentation has the authored grammar and rules.** -/
theorem ambientNuDeclaredCanonical_authored :
    ambientNuDeclaredCanonical.terms = ambientNu.terms ∧
      ambientNuDeclaredCanonical.rewrites = ambientNu.rewrites := by
  decide +kernel

/-- **The reference steps of mobile ambients with restriction are those of the presentation the compiler reads**, which
has the same rules. -/
theorem ambientNu_step_iff {source target : Pattern} :
    Step RelationEnv.empty ambientNu source target ↔
      Step RelationEnv.empty ambientNuDeclaredCanonical source target :=
  step_iff_of_rewrites RelationEnv.empty ambientNuDeclaredCanonical_authored.2.symm ambientNu_aligned

/-- **The exchange carries the swap of its two binders, and the other equations no declaration.** The exchange's two
sides are one pattern, a restriction of a restriction of `P`; its declaration gives `P` its binders as `#0, #1` on the
left and as `#1, #0` on the right (`TotalityControls.exchangeDeclaration`); it is read under its declaration in both
orientations. -/
theorem ambientNuDeclaredCanonical_declarations : ∀ e ∈ ambientNuDeclaredCanonical.equations,
    (e.name = "RestrictionExchange@0" → e.left = e.right ∧ readsRaw e = false ∧
      EquationRules.orientationDeclaredReads e .forward = true ∧
      EquationRules.orientationDeclaredReads e .reverse = true ∧
      e.bindings = some TotalityControls.exchangeDeclaration) ∧
    (e.name ≠ "RestrictionExchange@0" → e.bindings = none) := by
  decide_cbv

/-- **The compiled run, the restriction exchange under its declaration, is the sorted GSLT at the processes**, a
corollary of the checks (`CompiledGSLT.compile_correct`): the compiler reads the canonical presentation with the
declarations of its core rows (`ambientNu_coreDeclarations_canonical`), which passes the checks at `Proc`. -/
theorem ambientNu_compiledGSLT :
    RunsAsSortedGSLT RelationEnv.empty (withCoreDeclarations ambientNu ambientNuCore) ambientNuDeclaredCanonical
      procSort [] :=
  compile_correct ambientNu_coreDeclarations_canonical (by decide_cbv) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **Positive: scope extrusion enables an opening**, in mobile ambients with restriction, as with communication
(`ambientComm_extrusion_opens`). -/
theorem ambientNu_extrusion_opens : ∃ program, clausesOf ambientNuDeclaredCanonical [] = .ok program ∧
    (∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical FreeTypeContext.empty
      [nameSort] type openOutside t) ∧
    SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical [nameSort] procSort
      openOutside openInside ∧
    SortedStep (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical FreeTypeContext.empty [nameSort]
      procSort openInside opened ∧
    Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty ambientNuDeclaredCanonical) program moves)
      (placeRow [nameSort] procSort openOutside) (placeRow [nameSort] procSort opened) := by
  have outsideObject :
      OpenPatternWellSorted ambientNuDeclaredCanonical FreeTypeContext.empty [nameSort] procSort openOutside :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have insideObject :
      OpenPatternWellSorted ambientNuDeclaredCanonical FreeTypeContext.empty [nameSort] procSort openInside :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have openedObject :
      OpenPatternWellSorted ambientNuDeclaredCanonical FreeTypeContext.empty [nameSort] procSort opened :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have extruded :
      SortedEquationInstance (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical [nameSort] procSort
        openOutside openInside :=
    ⟨0, .oriented (equation := ambientNuDeclaredCanonical.equations[2]'(by decide +kernel)) (orientation := .forward)
      (scope := orientationScope ambientNuDeclaredCanonical
        (ambientNuDeclaredCanonical.equations[2]'(by decide +kernel)) .forward procSort)
      (initialBindings := [("rest", aPar [aAmb 0]), ("P", aOpen 1)])
      (finalBindings := [("rest", aPar [aAmb 0]), ("P", aOpen 1)]) (List.getElem_mem _) (by decide +kernel)
      outsideObject (by decide +kernel) (.nil _) (ruleTyping_of_check (by decide +kernel))
      (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩
  have extrusion :
      SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical [nameSort] procSort
        openOutside openInside :=
    .inContext .hole (.here outsideObject.1)
      (representationCompatible_of_not_binder _ (fun _ _ shape => Pattern.noConfusion shape)
        (fun _ _ _ shape => Pattern.noConfusion shape))
      (.inl extruded)
  have opening :
      SortedStep (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical FreeTypeContext.empty [nameSort]
        procSort openInside opened :=
    (TypesRedexesAt.step_iff_sortedStep (typesRedexesAt_of_check (by decide_cbv)) (by decide_cbv)
      (collectionChoiceDeterministic_of_check (by decide +kernel))
      (engineBasePremises_sorted (empty_rows ambientNuDeclaredCanonical _)
        (empty_builtinRows ambientNuDeclaredCanonical _))
      nameContext insideObject).mp ⟨2, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩
  have stuck :
      ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical fuel openOutside = [] := by
    have restricted : ∀ fuel,
        rewriteAt (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical fuel (aNu (aOpen 1)) = [] :=
      congruences_rewriteAt (stuck := [aOpen 1]) (by decide +kernel) (fun value inside => by
        simp only [List.mem_singleton] at inside
        subst inside
        exact unmatched_rewriteAt (by decide +kernel))
    have ambient :
        ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical fuel (aAmb 0) = [] :=
      congruences_rewriteAt (stuck := [aZero]) (by decide +kernel) (fun value inside => by
        simp only [List.mem_singleton] at inside
        subst inside
        exact unmatched_rewriteAt (by decide +kernel))
    exact congruences_rewriteAt (stuck := [aNu (aOpen 1), aAmb 0]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact restricted
      · exact ambient)
  obtain ⟨program, computed, -, compiled⟩ := ambientNu_compiledGSLT
  refine ⟨program, computed, fun _ _ => no_sortedStep_of_rewriteAt stuck, extrusion, opening,
    ((compiled nameContext).2.1 ⟨_, outsideObject⟩ ⟨_, openedObject⟩).mpr ⟨⟨_, openedObject⟩, .single ?_,
      Relation.EqvGen.refl _⟩⟩
  exact ⟨⟨_, insideObject⟩, ⟨_, openedObject⟩, Relation.EqvGen.rel _ _ extrusion, opening, Relation.EqvGen.refl _⟩

/-- **Negative: an ambient is not opened by a different name**, in mobile ambients with restriction. -/
theorem ambientNu_apartOpen_no_step :
    OpenPatternWellSorted ambientNuDeclaredCanonical FreeTypeContext.empty [nameSort, nameSort] procSort apartOpen ∧
      (∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical FreeTypeContext.empty
        [nameSort, nameSort] type apartOpen t) ∧
      ∃ program, clausesOf ambientNuDeclaredCanonical [] = .ok program ∧
        ∀ w, Moves (premiseRelations RelationEnv.empty ambientNuDeclaredCanonical) program moves
            (placeRow [nameSort, nameSort] procSort apartOpen) w →
          ∃ t : ObjectTerm ambientNuDeclaredCanonical [nameSort, nameSort] procSort,
            w = placeRow [nameSort, nameSort] procSort t.1 ∧
            (SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical
                [nameSort, nameSort] procSort apartOpen t.1 ∨
              SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical
                [nameSort, nameSort] procSort t.1 apartOpen) := by
  have object :
      OpenPatternWellSorted ambientNuDeclaredCanonical FreeTypeContext.empty [nameSort, nameSort] procSort
        apartOpen :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have ambient :
      ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical fuel (aAmb 0) = [] :=
    congruences_rewriteAt (stuck := [aZero]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_singleton] at inside
      subst inside
      exact unmatched_rewriteAt (by decide +kernel))
  have stuck :
      ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical fuel apartOpen = [] :=
    congruences_rewriteAt (stuck := [aOpen 1, aAmb 0]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact unmatched_rewriteAt (by decide +kernel)
      · exact ambient)
  have noStep : ∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ambientNuDeclaredCanonical
      FreeTypeContext.empty [nameSort, nameSort] type apartOpen t := fun _ _ => no_sortedStep_of_rewriteAt stuck
  obtain ⟨program, computed, -, compiled⟩ := ambientNu_compiledGSLT
  refine ⟨object, noStep, program, computed, fun w moved => ?_⟩
  obtain ⟨t, rfl, stepped | equated⟩ := ((compiled twoNames).1 ⟨_, object⟩ w).mp moved
  · exact absurd stepped (noStep _ _)
  · exact ⟨t, rfl, equated⟩

end Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients
