module

public import Mettapedia.GSLT.Compilation.EquationFreeModuleReach
public import Mettapedia.GSLT.Compilation.Hosting.Bag

/-!
# The two source semantics of the hostings

The structural hostings (`Hosting.FlatRoot`, `Hosting.Bag`) take as their source the one-step reduction of the engine,
`ContextualStep.Step (engineBasePremises relEnv)`, on all patterns of a language; the bag hosting reads it on
multisets of members (`BagRewritesOnTheStep.BagStep`). The theorem of the uniform compiler (`ModuleProgram.correct`)
takes the moves of the sorted GSLT on the object terms of a sort (`TypedEquations.ObjectMove`): a sorted step, or a
sorted equation step either way. This module states where the two agree, and separates them where they do not.

* **Agreement on the equation-free outputs of the compiler** (`step_iff_sortedStep`, `objectMove_iff_step`): for a
  presentation that `ModuleProgram.compileAt` accepts and that has no equation, no collection law and no algebra
  declaration (`LanguageDef.Source.isEquationFree`), at a well-sorted term of the sort in a context with no variable of a
  collection type, a step of the engine is a sorted step (through the reference step:
  `ReferenceStep.contextualStep_iff_step`, `ModuleProgram.referenceStep_iff_sorted`), and a move of the sorted GSLT is a
  step of the engine (`ModuleProgram.no_equation_at`). The object terms are closed under the steps of the engine
  (`step_closed`).
* **The flat root hosting, on the sorted source** (`restrictWeak`, `rootSortedWeak`, `rootSortedWeak_strict`): where
  the root compiler accepts the same presentation, the strict weak correspondence `FlatRoot.stepWeak` restricts to a
  strict weak correspondence from the object terms of the sort, with the moves of the sorted GSLT, to the step of the
  compiled program at one frame.
* **Outside that fragment the two differ, and both stay.**
  * The engine step relates all patterns; the sorted GSLT relates the object terms of one sort.
  * With equations, a move of the sorted GSLT may be an equation step, which is no step of the engine. The structural
    compilers refuse equations (`FlatRoot.compile_refuses_equations`).
  * The bag hosting's source is the engine step on bag patterns up to the arrangement of the members
    (`BagRewritesOnTheStep.bagStep_iff_arrangement`); the engine step is not invariant under arrangement
    (`Controls.bag_source_separates`, at an equation-free language). So the agreement above, which is about patterns,
    does not reach the bag source. Where a constructor declares a bag parameter, the sorted GSLT reads bags modulo
    their laws, and the language is not equation-free (`LanguageDef.Source.isEquationFree` excludes
    `usesCollection .hashBag`), so `ModuleProgram.no_equation_at` does not apply there either.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.SourceSemantics

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile contextualStep_iff_step)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext OpenPatternWellSorted)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm SortedStep collectionFreeContexts sortedStep_preserves)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Module ApplicationPolicy)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open RuleSyntax.Presentation.Schematic (Tm SState)
open RuleSyntax.Machines (stepSystem ReadsBag rootRules)
open Mettapedia.GSLT.Compilation.Uniform
open TypedEquations (ObjectMove)
open RootRewritesOnTheStep (encode)

/-! ## Agreement on the equation-free outputs of the compiler -/

section Agreement

variable {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
  {policy : ApplicationPolicy} {out : ModuleProgram.Output type}

/-- **The checks of the compiler give the reference profile** of the presentation it reads. -/
theorem referenceProfile_of_compileAt (compiled : ModuleProgram.compileAt library m type supply policy = .ok out) :
    ReferenceProfile out.entry.language.eraseBinderMetadata := by
  have checked := ((ModuleProgram.compileAt_iff (policy := policy) ..).mp compiled).2.1
  simp only [CompiledGSLT.checks, CompiledGSLT.presentationChecks, CompiledGSLT.sortChecks, Bool.and_eq_true,
    Option.isNone_iff_eq_none] at checked
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, aligned⟩, _⟩, _⟩, ⟨_, _⟩, _⟩ := checked
  exact CompiledGSLT.referenceProfile_iff_check.mpr aligned

/-- **At a well-sorted term, a step of the engine is a sorted step.** -/
theorem step_iff_sortedStep (compiled : ModuleProgram.compileAt library m type supply policy = .ok out)
    (env : RelationEnv) (sortedRows : out.entry.SortedRows env) {bound : List TypeExpr}
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty) {s t : Pattern}
    (wellSorted : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound type s) :
    Step (engineBasePremises env) out.entry.language.eraseBinderMetadata s t ↔
      SortedStep (engineBasePremises env) out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound type
        s t :=
  (contextualStep_iff_step env _ (referenceProfile_of_compileAt compiled)).trans
    (ModuleProgram.referenceStep_iff_sorted compiled env sortedRows bound legal wellSorted)

/-- **On the object terms of an equation-free output, a move of the sorted GSLT is a step of the engine.** -/
theorem objectMove_iff_step (compiled : ModuleProgram.compileAt library m type supply policy = .ok out)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (env : RelationEnv)
    (sortedRows : out.entry.SortedRows env) {bound : List TypeExpr}
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s t : ObjectTerm out.entry.language.eraseBinderMetadata bound type) :
    ObjectMove env out.entry.language.eraseBinderMetadata bound type s t ↔
      Step (engineBasePremises env) out.entry.language.eraseBinderMetadata s.1 t.1 := by
  rw [step_iff_sortedStep compiled env sortedRows legal s.2]
  exact ⟨fun moved => moved.resolve_right fun equation =>
    equation.elim (ModuleProgram.no_equation_at free) (ModuleProgram.no_equation_at free), .inl⟩

/-- **The object terms are closed under the steps of the engine.** -/
theorem step_closed (compiled : ModuleProgram.compileAt library m type supply policy = .ok out) (env : RelationEnv)
    (sortedRows : out.entry.SortedRows env) {bound : List TypeExpr}
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s : ObjectTerm out.entry.language.eraseBinderMetadata bound type) {t : Pattern}
    (stepped : Step (engineBasePremises env) out.entry.language.eraseBinderMetadata s.1 t) :
    OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound type t :=
  sortedStep_preserves ((step_iff_sortedStep compiled env sortedRows legal s.2).mp stepped)

end Agreement

/-! ## A hosting restricted to a part of its source -/

section Restrict

variable {inner source target : GSLT}

/-- **A weak correspondence restricted to a part of its source**: along an injective map of states whose steps are
exactly the steps between images, and whose images are closed under steps. -/
def restrictWeak (C : WeakCorrespondence source target) (embed : inner.Term → source.Term)
    (injective : Function.Injective embed) (steps : ∀ a b, inner.Step a b ↔ source.Step (embed a) (embed b))
    (closed : ∀ a y, source.Step (embed a) y → ∃ b, y = embed b) : WeakCorrespondence inner target where
  related a t := C.related (embed a) t
  shows a t := C.shows (embed a) t
  shows_unique first second := injective (C.shows_unique first second)
  potential a t := C.potential (embed a) t
  readStep := by
    intro a t t' related stepped
    rcases C.readStep related stepped with silent | ⟨y, sourceStep, related', shows'⟩
    · exact .inl silent
    · obtain ⟨b, rfl⟩ := closed a y sourceStep
      exact .inr ⟨b, (steps a b).mpr sourceStep, related', shows'⟩
  forward := by
    intro a b t related stepped
    exact C.forward related ((steps a b).mp stepped)

theorem restrictWeak_strict {C : WeakCorrespondence source target} (strict : Strict C)
    {embed : inner.Term → source.Term} {injective : Function.Injective embed}
    {steps : ∀ a b, inner.Step a b ↔ source.Step (embed a) (embed b)}
    {closed : ∀ a y, source.Step (embed a) y → ∃ b, y = embed b} :
    Strict (restrictWeak C embed injective steps closed) := by
  intro a t related
  exact strict related

end Restrict

/-! ## The flat root hosting on the sorted source -/

section Root

variable {library : ModuleProgram.Library} {m : Module} {type : TypeExpr} {supply : List String}
  {policy : ApplicationPolicy} {out : ModuleProgram.Output type} {schemas : List (Tm × Tm)}

/-- **The flat root hosting, on the sorted source**: for a presentation that the uniform compiler accepts, that is
equation-free, and that the root compiler accepts, the object terms of the sort with the moves of the sorted GSLT, in
every context with no variable of a collection type, correspond weakly to the step of the root program at one frame,
by the relation of `FlatRoot.stepWeak`. -/
noncomputable def rootSortedWeak (compiled : ModuleProgram.compileAt library m type supply policy = .ok out)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (env : RelationEnv)
    (sortedRows : out.entry.SortedRows env) {bound : List TypeExpr}
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (rootCompiled : RootRewritesOnTheStep.compile out.entry.language.eraseBinderMetadata = .ok schemas) :
    WeakCorrespondence
      (equalityGSLT (ObjectTerm out.entry.language.eraseBinderMetadata bound type)
        (ObjectMove env out.entry.language.eraseBinderMetadata bound type))
      (stepSystem ℕ (rootRules schemas)) :=
  restrictWeak (FlatRoot.stepWeak env rootCompiled) Subtype.val Subtype.val_injective
    (fun s t => objectMove_iff_step compiled free env sortedRows legal s t)
    (fun s _ stepped => ⟨⟨_, step_closed compiled env sortedRows legal s stepped⟩, rfl⟩)

theorem rootSortedWeak_strict (compiled : ModuleProgram.compileAt library m type supply policy = .ok out)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (env : RelationEnv)
    (sortedRows : out.entry.SortedRows env) {bound : List TypeExpr}
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (rootCompiled : RootRewritesOnTheStep.compile out.entry.language.eraseBinderMetadata = .ok schemas) :
    Strict (rootSortedWeak compiled free env sortedRows legal rootCompiled) :=
  restrictWeak_strict (FlatRoot.stepWeak_strict rootCompiled)

theorem rootSortedWeak_related_iff (compiled : ModuleProgram.compileAt library m type supply policy = .ok out)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (env : RelationEnv)
    (sortedRows : out.entry.SortedRows env) {bound : List TypeExpr}
    (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (rootCompiled : RootRewritesOnTheStep.compile out.entry.language.eraseBinderMetadata = .ok schemas)
    {s : ObjectTerm out.entry.language.eraseBinderMetadata bound type} {state : SState ℕ} :
    (rootSortedWeak compiled free env sortedRows legal rootCompiled).related s state ↔
      ReadsBag state {encode s.1} :=
  FlatRoot.stepWeak_related_iff rootCompiled

end Root

/-! ## Controls -/

namespace Controls

open BagRewritesOnTheStep (BagStep)
open BagRewritesOnTheStep.Controls (spend token leftWon equal_occurrences)

/-- **The bag source is not the engine step on bag patterns.** `spend` is equation-free. On multisets of members its
reduction takes two tokens to a token and a won token, in either arrangement; the engine step from the bag pattern of
two tokens reaches one arrangement only. -/
theorem bag_source_separates (relEnv : RelationEnv) :
    spend.isEquationFree = true ∧
      BagStep relEnv spend ↑[token, token] ↑[token, leftWon] ∧
      Step (engineBasePremises relEnv) spend (BagRewritesOnTheStep.bag [token, token])
        (BagRewritesOnTheStep.bag [leftWon, token]) ∧
      ¬ Step (engineBasePremises relEnv) spend (BagRewritesOnTheStep.bag [token, token])
        (BagRewritesOnTheStep.bag [token, leftWon]) := by
  have reached : Step (engineBasePremises relEnv) spend (BagRewritesOnTheStep.bag [token, token])
      (BagRewritesOnTheStep.bag [leftWon, token]) :=
    ((equal_occurrences (relEnv := relEnv) _).2).mpr rfl
  refine ⟨by decide, ⟨[token, token], [leftWon, token], rfl, Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _),
    reached⟩, reached, fun stepped => ?_⟩
  have same := ((equal_occurrences (relEnv := relEnv) _).2).mp stepped
  simp [BagRewritesOnTheStep.bag, token, leftWon] at same

end Controls

#print axioms referenceProfile_of_compileAt
#print axioms step_iff_sortedStep
#print axioms objectMove_iff_step
#print axioms step_closed
#print axioms restrictWeak
#print axioms restrictWeak_strict
#print axioms rootSortedWeak
#print axioms rootSortedWeak_strict
#print axioms rootSortedWeak_related_iff
#print axioms Controls.bag_source_separates

end Mettapedia.GSLT.Compilation.Hosting.SourceSemantics
