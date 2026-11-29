import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi
import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceAmbients

/-!
# The compiled run modulo the equations: mobile ambients

The compiler refuses the authored presentations of mobile ambients with restriction (`AmbientNu`) and with
communication besides (`AmbientComm`) at their first equation with named binders
(`TypedCorrespondenceAmbients.ambientComm_refused`, `ambientNu_refused`), and compiles their canonical presentations,
their binders' display names erased (`EquationRules.compile`). A canonical presentation has the authored grammar, by
construction, and the authored rules (`TypedCorrespondenceAmbients.ambientComm_canonical_rewrites`), so it takes the
authored reference steps (`ambientComm_step_iff`, `ambientNu_step_iff`, by
`TypedEquationsProcessCalculi.step_iff_of_rewrites`).

* **The theorems** (`ambientComm_compiledGSLT`, `ambientNu_compiledGSLT`). Each canonical presentation types its redexes
  at the processes, reads its equations plainly (restriction, scope extrusion, replication, the ambient boundary, and in
  `AmbientComm` the capability paths and prefixes), and binds only names and capabilities. So, in every context with no
  variable of a collection type, the compiled run moves from the row of a process exactly as the sorted GSLT does, and
  reaches exactly what the sorted GSLT reaches modulo its equations. The restriction exchange, `ν x0. ν x1. P =
  ν x1. ν x0. P`, is read by the capture convention: its erased sides are one pattern, so it relates a process only to
  itself (`ambientComm_exchange_capture`, `ambientNu_exchange_capture`).

**Positive: scope extrusion enables an opening.** Over the name `a`, no step leaves `{ν x. open a. 0, a[0]}`; modulo
scope extrusion it is `ν x. {open a. 0, a[0]}`, which opens to `ν x. {0, 0}`, and the compiled run reaches its row
(`ambientComm_extrusion_opens`, `ambientNu_extrusion_opens`).

**Negative: an ambient is not opened by a different name.** Over the names `a` and `b`, no step leaves
`{open a. 0, b[0]}`, so every move of the run from its row is an equation move (`ambientComm_apartOpen_no_step`,
`ambientNu_apartOpen_no_step`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises rewriteAt mem_rewriteAt_iff_stepAt)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step ReferenceProfile)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedEquationInstance SortedEquationContextStep
  representationCompatible_of_not_binder)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (orientationScope)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open DemandTransformation (Moves)
open DemandRules (premiseRelations)
open EquationRules (clausesOf moves placeRow)
open TypedEquations
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open TypedCorrespondenceModules (procSort nameSort)
open TypedCorrespondenceProcessCalculi (typesRedexesOn_proc)
open TypedCorrespondenceAmbients (ambientComm ambientComm_aligned ambientCommCanonical ambientComm_canonical_rewrites
  ambientNu ambientNu_aligned ambientNuCanonical ambientNu_canonical_rewrites nameContext)
open TypedEquationsProcessCalculi (unmatched_rewriteAt congruences_rewriteAt no_sortedStep_of_rewriteAt
  step_iff_of_rewrites twoNames)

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

theorem ambientComm_step_iff {source target : Pattern} :
    Step RelationEnv.empty ambientComm source target ↔ Step RelationEnv.empty ambientCommCanonical source target :=
  step_iff_of_rewrites RelationEnv.empty ambientComm_canonical_rewrites.symm ambientComm_aligned

theorem ambientCommCanonical_valid : ambientCommCanonical.validate = [] := by decide_cbv

theorem ambientCommCanonical_choice : CollectionChoiceDeterministic ambientCommCanonical :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem ambientCommCanonical_aligned : ReferenceProfile ambientCommCanonical := by
  unfold ReferenceProfile
  decide +kernel

/-- **Mobile ambients with communication type their redexes at the processes.** -/
theorem ambientCommCanonical_typesRedexesOn :
    TypesRedexesOn [] ambientCommCanonical FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty)
      {procSort} :=
  typesRedexesOn_proc ambientCommCanonical_valid (by decide +kernel) (by decide_cbv) (by decide_cbv)

/-- **The equations of mobile ambients with communication are read plainly.** -/
theorem ambientCommCanonical_readPlainly : ∀ e ∈ ambientCommCanonical.equations, EquationReadPlainly e := by
  decide_cbv

/-- **The binders of mobile ambients with communication are of no collection type**: a restriction and a receive of a
name bind a name, a receive of a capability a capability. -/
theorem ambientCommCanonical_bindersClosed :
    BindersClosed ambientCommCanonical procSort (collectionFreeContexts FreeTypeContext.empty) :=
  bindersClosed_collectionFree (by decide_cbv)

/-- **The restriction exchange is read by the capture convention**: its authored sides differ only in the display names
of their binders. -/
theorem ambientComm_exchange_capture : ∀ e ∈ ambientComm.equations, e.name = "RestrictionExchange@0" →
    e.left ≠ e.right ∧ e.left.eraseBinderMetadata = e.right.eraseBinderMetadata := by
  decide_cbv

theorem ambientCommCanonical_compiles : ∃ program, clausesOf ambientCommCanonical [] = .ok program := by
  have compiles : (clausesOf ambientCommCanonical []).isOk = true := by decide +kernel
  cases outcome : clausesOf ambientCommCanonical [] with
  | ok program => exact ⟨program, rfl⟩
  | error _ => rw [outcome] at compiles; cases compiles

/-- **The compiled run of mobile ambients with communication is their sorted GSLT at the processes**, on the canonical
presentation, which the compiler reads and which has the authored grammar and rules. In every context with no variable
of a collection type, a move of the compiled run from the row of a process is exactly a move of the sorted GSLT, to the
row of a process, and the run reaches the row of a process `t` from the row of a process `s` exactly when the rewrites
of the sorted GSLT reach from `s` a process equivalent to `t` modulo its equations. -/
theorem ambientComm_compiledGSLT : ∃ program, clausesOf ambientCommCanonical [] = .ok program ∧
    ∀ {bound : List TypeExpr}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      (∀ (s : ObjectTerm ambientCommCanonical bound procSort) (w : Expr),
        Moves (premiseRelations RelationEnv.empty ambientCommCanonical) program moves (placeRow bound procSort s.1) w ↔
          ∃ t : ObjectTerm ambientCommCanonical bound procSort, w = placeRow bound procSort t.1 ∧
            ObjectMove RelationEnv.empty ambientCommCanonical bound procSort s t) ∧
      ∀ s t : ObjectTerm ambientCommCanonical bound procSort,
        Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty ambientCommCanonical) program moves)
            (placeRow bound procSort s.1) (placeRow bound procSort t.1) ↔
          ∃ u, Relation.ReflTransGen
              (objectGSLT (engineBasePremises RelationEnv.empty) ambientCommCanonical bound procSort).Step s u ∧
            (objectEquations (engineBasePremises RelationEnv.empty) ambientCommCanonical bound procSort).r u t := by
  obtain ⟨program, computed⟩ := ambientCommCanonical_compiles
  exact ⟨program, computed, fun inContext =>
    ⟨fun _ _ => compiledMove_iff (signatures := []) ambientCommCanonical_valid ambientCommCanonical_choice
        ambientCommCanonical_aligned (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _)
        ambientCommCanonical_typesRedexesOn (onObjects_of_readPlainly ambientCommCanonical_readPlainly)
        (suppliesChoices_of_readPlainly ambientCommCanonical_readPlainly []) computed inContext (Set.mem_singleton _)
        ambientCommCanonical_bindersClosed,
      fun _ _ => compiledReach_iff (signatures := []) ambientCommCanonical_valid ambientCommCanonical_choice
        ambientCommCanonical_aligned (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _)
        ambientCommCanonical_typesRedexesOn (onObjects_of_readPlainly ambientCommCanonical_readPlainly)
        (suppliesChoices_of_readPlainly ambientCommCanonical_readPlainly []) computed inContext (Set.mem_singleton _)
        ambientCommCanonical_bindersClosed⟩⟩

/-- **Positive: scope extrusion enables an opening.** Over the name `a`, no step leaves `{ν x. open a. 0, a[0]}`: the
opening is under the restriction of `x` and the ambient outside it. Modulo scope extrusion it is
`ν x. {open a. 0, a[0]}`, which opens to `ν x. {0, 0}`. The compiled run moves from the first row to the second by an
equation move and from there to the third by a step move, and reaches the third, as `ambientComm_compiledGSLT`
states. -/
theorem ambientComm_extrusion_opens : ∃ program, clausesOf ambientCommCanonical [] = .ok program ∧
    (∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ambientCommCanonical FreeTypeContext.empty
      [nameSort] type openOutside t) ∧
    SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientCommCanonical [nameSort] procSort
      openOutside openInside ∧
    SortedStep (engineBasePremises RelationEnv.empty) ambientCommCanonical FreeTypeContext.empty [nameSort] procSort
      openInside opened ∧
    Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty ambientCommCanonical) program moves)
      (placeRow [nameSort] procSort openOutside) (placeRow [nameSort] procSort opened) := by
  have outsideObject :
      OpenPatternWellSorted ambientCommCanonical FreeTypeContext.empty [nameSort] procSort openOutside :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have insideObject :
      OpenPatternWellSorted ambientCommCanonical FreeTypeContext.empty [nameSort] procSort openInside :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have openedObject : OpenPatternWellSorted ambientCommCanonical FreeTypeContext.empty [nameSort] procSort opened :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have extruded : SortedEquationInstance (engineBasePremises RelationEnv.empty) ambientCommCanonical [nameSort] procSort
      openOutside openInside :=
    ⟨0, .oriented (equation := ambientCommCanonical.equations[2]'(by decide +kernel)) (orientation := .forward)
      (scope := orientationScope ambientCommCanonical (ambientCommCanonical.equations[2]'(by decide +kernel)) .forward
        procSort)
      (initialBindings := [("rest", aPar [aAmb 0]), ("P", aOpen 1)])
      (finalBindings := [("rest", aPar [aAmb 0]), ("P", aOpen 1)]) (List.getElem_mem _) (by decide +kernel)
      outsideObject (by decide +kernel) (.nil _) (ruleTyping_of_check (by decide +kernel))
      (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩
  have extrusion : SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientCommCanonical [nameSort]
      procSort openOutside openInside :=
    .inContext .hole (.here outsideObject.1)
      (representationCompatible_of_not_binder _ (fun _ _ shape => Pattern.noConfusion shape)
        (fun _ _ _ shape => Pattern.noConfusion shape))
      (.inl extruded)
  have opening : SortedStep (engineBasePremises RelationEnv.empty) ambientCommCanonical FreeTypeContext.empty
      [nameSort] procSort openInside opened :=
    (TypesRedexesAt.step_iff_sortedStep ⟨{procSort}, Set.mem_singleton _, ambientCommCanonical_typesRedexesOn⟩
      ambientCommCanonical_valid ambientCommCanonical_choice
      (engineBasePremises_sorted (empty_rows ambientCommCanonical _) (empty_builtinRows ambientCommCanonical _))
      nameContext insideObject).mp ⟨2, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩
  have stuck : ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientCommCanonical fuel openOutside = [] := by
    have restricted : ∀ fuel,
        rewriteAt (engineBasePremises RelationEnv.empty) ambientCommCanonical fuel (aNu (aOpen 1)) = [] :=
      congruences_rewriteAt (stuck := [aOpen 1]) (by decide +kernel) (fun value inside => by
        simp only [List.mem_singleton] at inside
        subst inside
        exact unmatched_rewriteAt (by decide +kernel))
    have ambient : ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientCommCanonical fuel (aAmb 0) = [] :=
      congruences_rewriteAt (stuck := [aZero]) (by decide +kernel) (fun value inside => by
        simp only [List.mem_singleton] at inside
        subst inside
        exact unmatched_rewriteAt (by decide +kernel))
    exact congruences_rewriteAt (stuck := [aNu (aOpen 1), aAmb 0]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact restricted
      · exact ambient)
  obtain ⟨program, computed, compiled⟩ := ambientComm_compiledGSLT
  refine ⟨program, computed, fun _ _ => no_sortedStep_of_rewriteAt stuck, extrusion, opening,
    ((compiled nameContext).2 ⟨_, outsideObject⟩ ⟨_, openedObject⟩).mpr ⟨⟨_, openedObject⟩, .single ?_,
      Relation.EqvGen.refl _⟩⟩
  exact ⟨⟨_, insideObject⟩, ⟨_, openedObject⟩, Relation.EqvGen.rel _ _ extrusion, opening, Relation.EqvGen.refl _⟩

/-- **Negative: an ambient is not opened by a different name.** Over the names `a` and `b`, `{open a. 0, b[0]}` is a
process, and no sorted step at any sort leaves it. So every move of the compiled run from its row is an equation
move. -/
theorem ambientComm_apartOpen_no_step :
    OpenPatternWellSorted ambientCommCanonical FreeTypeContext.empty [nameSort, nameSort] procSort apartOpen ∧
      (∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ambientCommCanonical FreeTypeContext.empty
        [nameSort, nameSort] type apartOpen t) ∧
      ∃ program, clausesOf ambientCommCanonical [] = .ok program ∧
        ∀ w, Moves (premiseRelations RelationEnv.empty ambientCommCanonical) program moves
            (placeRow [nameSort, nameSort] procSort apartOpen) w →
          ∃ t : ObjectTerm ambientCommCanonical [nameSort, nameSort] procSort,
            w = placeRow [nameSort, nameSort] procSort t.1 ∧
            (SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientCommCanonical
                [nameSort, nameSort] procSort apartOpen t.1 ∨
              SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientCommCanonical
                [nameSort, nameSort] procSort t.1 apartOpen) := by
  have object :
      OpenPatternWellSorted ambientCommCanonical FreeTypeContext.empty [nameSort, nameSort] procSort apartOpen :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have ambient : ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientCommCanonical fuel (aAmb 0) = [] :=
    congruences_rewriteAt (stuck := [aZero]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_singleton] at inside
      subst inside
      exact unmatched_rewriteAt (by decide +kernel))
  have stuck : ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientCommCanonical fuel apartOpen = [] :=
    congruences_rewriteAt (stuck := [aOpen 1, aAmb 0]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact unmatched_rewriteAt (by decide +kernel)
      · exact ambient)
  have noStep : ∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ambientCommCanonical
      FreeTypeContext.empty [nameSort, nameSort] type apartOpen t := fun _ _ => no_sortedStep_of_rewriteAt stuck
  obtain ⟨program, computed, compiled⟩ := ambientComm_compiledGSLT
  refine ⟨object, noStep, program, computed, fun w moved => ?_⟩
  obtain ⟨t, rfl, stepped | equated⟩ := ((compiled twoNames).1 ⟨_, object⟩ w).mp moved
  · exact absurd stepped (noStep _ _)
  · exact ⟨t, rfl, equated⟩

/-! ## Mobile ambients with restriction -/

theorem ambientNu_step_iff {source target : Pattern} :
    Step RelationEnv.empty ambientNu source target ↔ Step RelationEnv.empty ambientNuCanonical source target :=
  step_iff_of_rewrites RelationEnv.empty ambientNu_canonical_rewrites.symm ambientNu_aligned

theorem ambientNuCanonical_valid : ambientNuCanonical.validate = [] := by decide_cbv

theorem ambientNuCanonical_choice : CollectionChoiceDeterministic ambientNuCanonical :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem ambientNuCanonical_aligned : ReferenceProfile ambientNuCanonical := by
  unfold ReferenceProfile
  decide +kernel

/-- **Mobile ambients with restriction type their redexes at the processes.** -/
theorem ambientNuCanonical_typesRedexesOn :
    TypesRedexesOn [] ambientNuCanonical FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty)
      {procSort} :=
  typesRedexesOn_proc ambientNuCanonical_valid (by decide +kernel) (by decide_cbv) (by decide_cbv)

/-- **The equations of mobile ambients with restriction are read plainly.** -/
theorem ambientNuCanonical_readPlainly : ∀ e ∈ ambientNuCanonical.equations, EquationReadPlainly e := by
  decide_cbv

/-- **The binders of mobile ambients with restriction are of no collection type**: a restriction binds a name. -/
theorem ambientNuCanonical_bindersClosed :
    BindersClosed ambientNuCanonical procSort (collectionFreeContexts FreeTypeContext.empty) :=
  bindersClosed_collectionFree (by decide_cbv)

/-- **The restriction exchange is read by the capture convention**: its authored sides differ only in the display names
of their binders. -/
theorem ambientNu_exchange_capture : ∀ e ∈ ambientNu.equations, e.name = "RestrictionExchange@0" →
    e.left ≠ e.right ∧ e.left.eraseBinderMetadata = e.right.eraseBinderMetadata := by
  decide_cbv

theorem ambientNuCanonical_compiles : ∃ program, clausesOf ambientNuCanonical [] = .ok program := by
  have compiles : (clausesOf ambientNuCanonical []).isOk = true := by decide +kernel
  cases outcome : clausesOf ambientNuCanonical [] with
  | ok program => exact ⟨program, rfl⟩
  | error _ => rw [outcome] at compiles; cases compiles

/-- **The compiled run of mobile ambients with restriction is their sorted GSLT at the processes**, on the canonical
presentation, as for the calculus with communication (`ambientComm_compiledGSLT`). -/
theorem ambientNu_compiledGSLT : ∃ program, clausesOf ambientNuCanonical [] = .ok program ∧
    ∀ {bound : List TypeExpr}, bound ∈ collectionFreeContexts FreeTypeContext.empty →
      (∀ (s : ObjectTerm ambientNuCanonical bound procSort) (w : Expr),
        Moves (premiseRelations RelationEnv.empty ambientNuCanonical) program moves (placeRow bound procSort s.1) w ↔
          ∃ t : ObjectTerm ambientNuCanonical bound procSort, w = placeRow bound procSort t.1 ∧
            ObjectMove RelationEnv.empty ambientNuCanonical bound procSort s t) ∧
      ∀ s t : ObjectTerm ambientNuCanonical bound procSort,
        Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty ambientNuCanonical) program moves)
            (placeRow bound procSort s.1) (placeRow bound procSort t.1) ↔
          ∃ u, Relation.ReflTransGen
              (objectGSLT (engineBasePremises RelationEnv.empty) ambientNuCanonical bound procSort).Step s u ∧
            (objectEquations (engineBasePremises RelationEnv.empty) ambientNuCanonical bound procSort).r u t := by
  obtain ⟨program, computed⟩ := ambientNuCanonical_compiles
  exact ⟨program, computed, fun inContext =>
    ⟨fun _ _ => compiledMove_iff (signatures := []) ambientNuCanonical_valid ambientNuCanonical_choice
        ambientNuCanonical_aligned (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _)
        ambientNuCanonical_typesRedexesOn (onObjects_of_readPlainly ambientNuCanonical_readPlainly)
        (suppliesChoices_of_readPlainly ambientNuCanonical_readPlainly []) computed inContext (Set.mem_singleton _)
        ambientNuCanonical_bindersClosed,
      fun _ _ => compiledReach_iff (signatures := []) ambientNuCanonical_valid ambientNuCanonical_choice
        ambientNuCanonical_aligned (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _)
        ambientNuCanonical_typesRedexesOn (onObjects_of_readPlainly ambientNuCanonical_readPlainly)
        (suppliesChoices_of_readPlainly ambientNuCanonical_readPlainly []) computed inContext (Set.mem_singleton _)
        ambientNuCanonical_bindersClosed⟩⟩

/-- **Positive: scope extrusion enables an opening**, in mobile ambients with restriction, as with communication
(`ambientComm_extrusion_opens`). -/
theorem ambientNu_extrusion_opens : ∃ program, clausesOf ambientNuCanonical [] = .ok program ∧
    (∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ambientNuCanonical FreeTypeContext.empty
      [nameSort] type openOutside t) ∧
    SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientNuCanonical [nameSort] procSort
      openOutside openInside ∧
    SortedStep (engineBasePremises RelationEnv.empty) ambientNuCanonical FreeTypeContext.empty [nameSort] procSort
      openInside opened ∧
    Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty ambientNuCanonical) program moves)
      (placeRow [nameSort] procSort openOutside) (placeRow [nameSort] procSort opened) := by
  have outsideObject :
      OpenPatternWellSorted ambientNuCanonical FreeTypeContext.empty [nameSort] procSort openOutside :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have insideObject :
      OpenPatternWellSorted ambientNuCanonical FreeTypeContext.empty [nameSort] procSort openInside :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have openedObject : OpenPatternWellSorted ambientNuCanonical FreeTypeContext.empty [nameSort] procSort opened :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have extruded : SortedEquationInstance (engineBasePremises RelationEnv.empty) ambientNuCanonical [nameSort] procSort
      openOutside openInside :=
    ⟨0, .oriented (equation := ambientNuCanonical.equations[2]'(by decide +kernel)) (orientation := .forward)
      (scope := orientationScope ambientNuCanonical (ambientNuCanonical.equations[2]'(by decide +kernel)) .forward
        procSort)
      (initialBindings := [("rest", aPar [aAmb 0]), ("P", aOpen 1)])
      (finalBindings := [("rest", aPar [aAmb 0]), ("P", aOpen 1)]) (List.getElem_mem _) (by decide +kernel)
      outsideObject (by decide +kernel) (.nil _) (ruleTyping_of_check (by decide +kernel))
      (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩
  have extrusion : SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientNuCanonical [nameSort]
      procSort openOutside openInside :=
    .inContext .hole (.here outsideObject.1)
      (representationCompatible_of_not_binder _ (fun _ _ shape => Pattern.noConfusion shape)
        (fun _ _ _ shape => Pattern.noConfusion shape))
      (.inl extruded)
  have opening : SortedStep (engineBasePremises RelationEnv.empty) ambientNuCanonical FreeTypeContext.empty
      [nameSort] procSort openInside opened :=
    (TypesRedexesAt.step_iff_sortedStep ⟨{procSort}, Set.mem_singleton _, ambientNuCanonical_typesRedexesOn⟩
      ambientNuCanonical_valid ambientNuCanonical_choice
      (engineBasePremises_sorted (empty_rows ambientNuCanonical _) (empty_builtinRows ambientNuCanonical _))
      nameContext insideObject).mp ⟨2, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩
  have stuck : ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientNuCanonical fuel openOutside = [] := by
    have restricted : ∀ fuel,
        rewriteAt (engineBasePremises RelationEnv.empty) ambientNuCanonical fuel (aNu (aOpen 1)) = [] :=
      congruences_rewriteAt (stuck := [aOpen 1]) (by decide +kernel) (fun value inside => by
        simp only [List.mem_singleton] at inside
        subst inside
        exact unmatched_rewriteAt (by decide +kernel))
    have ambient : ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientNuCanonical fuel (aAmb 0) = [] :=
      congruences_rewriteAt (stuck := [aZero]) (by decide +kernel) (fun value inside => by
        simp only [List.mem_singleton] at inside
        subst inside
        exact unmatched_rewriteAt (by decide +kernel))
    exact congruences_rewriteAt (stuck := [aNu (aOpen 1), aAmb 0]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact restricted
      · exact ambient)
  obtain ⟨program, computed, compiled⟩ := ambientNu_compiledGSLT
  refine ⟨program, computed, fun _ _ => no_sortedStep_of_rewriteAt stuck, extrusion, opening,
    ((compiled nameContext).2 ⟨_, outsideObject⟩ ⟨_, openedObject⟩).mpr ⟨⟨_, openedObject⟩, .single ?_,
      Relation.EqvGen.refl _⟩⟩
  exact ⟨⟨_, insideObject⟩, ⟨_, openedObject⟩, Relation.EqvGen.rel _ _ extrusion, opening, Relation.EqvGen.refl _⟩

/-- **Negative: an ambient is not opened by a different name**, in mobile ambients with restriction. -/
theorem ambientNu_apartOpen_no_step :
    OpenPatternWellSorted ambientNuCanonical FreeTypeContext.empty [nameSort, nameSort] procSort apartOpen ∧
      (∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ambientNuCanonical FreeTypeContext.empty
        [nameSort, nameSort] type apartOpen t) ∧
      ∃ program, clausesOf ambientNuCanonical [] = .ok program ∧
        ∀ w, Moves (premiseRelations RelationEnv.empty ambientNuCanonical) program moves
            (placeRow [nameSort, nameSort] procSort apartOpen) w →
          ∃ t : ObjectTerm ambientNuCanonical [nameSort, nameSort] procSort,
            w = placeRow [nameSort, nameSort] procSort t.1 ∧
            (SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientNuCanonical
                [nameSort, nameSort] procSort apartOpen t.1 ∨
              SortedEquationContextStep (engineBasePremises RelationEnv.empty) ambientNuCanonical
                [nameSort, nameSort] procSort t.1 apartOpen) := by
  have object :
      OpenPatternWellSorted ambientNuCanonical FreeTypeContext.empty [nameSort, nameSort] procSort apartOpen :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have ambient : ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientNuCanonical fuel (aAmb 0) = [] :=
    congruences_rewriteAt (stuck := [aZero]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_singleton] at inside
      subst inside
      exact unmatched_rewriteAt (by decide +kernel))
  have stuck : ∀ fuel, rewriteAt (engineBasePremises RelationEnv.empty) ambientNuCanonical fuel apartOpen = [] :=
    congruences_rewriteAt (stuck := [aOpen 1, aAmb 0]) (by decide +kernel) (fun value inside => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact unmatched_rewriteAt (by decide +kernel)
      · exact ambient)
  have noStep : ∀ type t, ¬ SortedStep (engineBasePremises RelationEnv.empty) ambientNuCanonical
      FreeTypeContext.empty [nameSort, nameSort] type apartOpen t := fun _ _ => no_sortedStep_of_rewriteAt stuck
  obtain ⟨program, computed, compiled⟩ := ambientNu_compiledGSLT
  refine ⟨object, noStep, program, computed, fun w moved => ?_⟩
  obtain ⟨t, rfl, stepped | equated⟩ := ((compiled twoNames).1 ⟨_, object⟩ w).mp moved
  · exact absurd stepped (noStep _ _)
  · exact ⟨t, rfl, equated⟩

end Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients

#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientComm_step_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientComm_exchange_capture
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientComm_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientComm_extrusion_opens
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientComm_apartOpen_no_step
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientNu_step_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientNu_exchange_capture
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientNu_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientNu_extrusion_opens
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsAmbients.ambientNu_apartOpen_no_step
