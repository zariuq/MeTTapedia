import Mettapedia.GSLT.Compilation.Uniform.TypedEquations
import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls
import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-!
# Controls: the compiled equation steps at typed places

Each presentation below is compiled over the supply of its constructors' labels, and is an instance of the typed
theorems (`TypedEquations.derives_equation_typed`, `TypedEquations.compiledMove_iff`).

* **A real presentation with an equation.** `AliasedAsWritten` equates `A` with `B` and steps `B` to `C`. The run's
  moves from its closed object terms are exactly the sorted theory's (`aliased_compiled`), and `A` reaches `C` in the
  sorted GSLT modulo its equations (`aliased_reaches`).
* **ρ: a bare-variable side read only at its sort.** `QuoteDrop` equates `@(*N)` with a name `N`. At the sort `Name`
  the compiled relation relates `@(*@0)` and `@0` both ways (`quoteDrop_at_name`, `quoteDrop_taken_back`); at the sort
  `Proc` it does not relate the process `0` to `@(*0)` (`zero_stays_at_its_sort`). The permissive equation theory does
  relate them, and `@(*0)` is a term of no sort (`quoteDrop_leaves_carrier`). The instance is ρ's equational
  presentation: its grammar, `QuoteDrop` and the laws of `PPar`, without its rewrites.
* **UnivAlg.** The authored presentation declares no sort for the variables of its equations; elaboration sorts them by
  their positions, each at the one sort `Elem` (`univAlg_inferred`), so every equation is typed there
  (`univAlg_typed`), and the compiled relation of the authored module reads `Mult x One = x`, its bare-variable side
  `x` too (`univAlg_absorbs_one`).
* **A one-sided name chosen by a guarded generator.** Chaos equates `PPar {PChaos, P}` with `PChaos`. Taken back from
  `PChaos`, the compiled relation chooses for `P` an object term of `Proc` (`chaos_chooses_a_process`), and neither a
  label that is no term of the presentation (`chaos_guard_rejects_stray`) nor the name `P` itself
  (`chaos_guard_rejects_literal`). The permissive theory relates `PChaos` to both, which leave the carrier
  (`chaos_choice_leaves_carrier`, `chaos_literal_leaves_carrier`).

Equations that move a value across a binder, scope extrusion among them, are controlled in `ScopeExtrusionControls`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../artifacts/oslf-languages/Aliased.module"
#module_file "../../../../artifacts/oslf-languages/Rho.module"
#module_file "../../../../artifacts/upstream-authoring-20261008/UnivAlg.module"

namespace Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises PremisesAt)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step StepValid ReferenceProfile captureSitesOf EquationStep
  contextualStep_iff_step)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedEquationContextStep SortedEquationInstanceAt
  DerivedInstance)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)
open DemandTransformation (Clause Derives Moves)
open DemandRules (premiseRelations stepRelation)
open EquationRules (clausesOf clausesOf_spec equationRelation moves placeRow)
open TypedEquations
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

private instance : DecidableEq LanguageDef := fun first second => by
  cases first
  cases second
  exact decidable_of_iff' _ (Iff.of_eq (LanguageDef.mk.injEq _ _ _ _ _ _ _ _ _ _))

/-- The labels of a presentation's constructors, the supply of its runs. -/
def labelsOf (language : LanguageDef) : List String := language.terms.map (·.label)

theorem labelsOf_supplied (language : LanguageDef) : ∀ rule ∈ language.terms, rule.label ∈ labelsOf language :=
  fun _ member => List.mem_map_of_mem member

/-- A presentation without rewrites types its redexes at every set of sorts. -/
theorem typesRedexesOn_of_ruleFree {language : LanguageDef} (ruleFree : language.rewrites = [])
    (contexts : Set (List TypeExpr)) (sorts : Set TypeExpr) :
    TypesRedexesOn [] language FreeTypeContext.empty contexts sorts := by
  intro rule member
  rw [ruleFree] at member
  cases member

/-! ## A real presentation with an equation -/

/-- The authored presentation `AliasedAsWritten`, quoted. -/
def aliasedLanguage : LanguageDef := module_language_view% AliasedAsWritten.language.toOption

theorem aliasedLanguage_loaded : AliasedAsWritten.language.toOption = some aliasedLanguage := by decide +kernel

/-- The sort of the presentation. -/
def termSort : TypeExpr := .base "Term"

def aTerm : Pattern := .apply "A" []
def bTerm : Pattern := .apply "B" []
def cTerm : Pattern := .apply "C" []

theorem aliased_valid : aliasedLanguage.validate = [] := by decide_cbv

theorem aliased_choice : CollectionChoiceDeterministic aliasedLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem aliased_aligned : ReferenceProfile aliasedLanguage := by
  unfold ReferenceProfile
  decide +kernel

theorem aliased_typesRedexes : TypesRedexes [] aliasedLanguage FreeTypeContext.empty Set.univ := by
  intro rule member
  simp only [aliasedLanguage, List.mem_singleton] at member
  subst member
  exact ruleTypesRedexes_of_headed aliased_valid (scope := BinderScope.empty) (ruleType := termSort)
    (MatchSorted.of_premiseFree (ruleTyping_of_check (by decide +kernel)) rfl (by decide +kernel)
      (by decide +kernel) (fun _ inside => by simp [restNames, restNamesList] at inside))
    (exists_apply_of_constructorHeaded (by decide +kernel))

theorem aliased_onObjects : EquationsOnObjects [] aliasedLanguage Set.univ Set.univ where
  aligned := by
    intro equation member _ orientation
    simp only [aliasedLanguage, List.mem_singleton] at member
    subst member
    cases orientation <;> decide +kernel
  matchSorted := by
    intro equation member raw
    simp only [aliasedLanguage, List.mem_singleton] at member
    subst member
    exact orientationsMatchSorted_of_premiseFree raw rfl (by decide +kernel) (by decide +kernel)
  steps := by
    intro equation member
    simp only [aliasedLanguage, List.mem_singleton] at member
    subst member
    exact orientationStepsIn_of_premiseFree rfl
  plain := by decide +kernel
  distinct := by
    intro equation member _
    revert equation
    decide +kernel

/-- A closed object term of the presentation's sort. -/
theorem object_of_check {pattern : Pattern}
    (checked : checkOpenPatternWellSorted aliasedLanguage FreeTypeContext.empty [] termSort pattern = true) :
    OpenPatternWellSorted aliasedLanguage FreeTypeContext.empty [] termSort pattern :=
  checkOpenPatternWellSorted_sound checked

def aObject : ObjectTerm aliasedLanguage [] termSort := ⟨aTerm, object_of_check (by decide +kernel)⟩
def bObject : ObjectTerm aliasedLanguage [] termSort := ⟨bTerm, object_of_check (by decide +kernel)⟩
def cObject : ObjectTerm aliasedLanguage [] termSort := ⟨cTerm, object_of_check (by decide +kernel)⟩

/-- The equation step `A = B` at the root, a sorted step at the sort of its place. -/
theorem alias_step :
    SortedEquationContextStep (engineBasePremises RelationEnv.empty) aliasedLanguage [] termSort aTerm bTerm :=
  .inContext .hole (.here aObject.2.1) (representationCompatible_apply "A" "B" [] [])
    (.inl ⟨0, .oriented (equation := aliasedLanguage.equations.head (by decide)) (orientation := .forward)
      (scope := BinderScope.empty)
      (initialBindings := []) (finalBindings := []) (List.Mem.head _) rfl aObject.2
      (by decide +kernel) (.nil _) (ruleTyping_of_check (by decide +kernel))
      (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
      (by decide +kernel)⟩)

/-- The step `B ~> C`, sorted at the presentation's sort: the reference step there. -/
theorem fire_step :
    SortedStep (engineBasePremises RelationEnv.empty) aliasedLanguage FreeTypeContext.empty [] termSort bTerm cTerm :=
  ((aliased_typesRedexes.typesRedexesAt termSort).step_iff_sortedStep aliased_valid aliased_choice
    (engineBasePremises_sorted (empty_rows _ _) (empty_builtinRows _ _)) (Set.mem_univ []) bObject.2).mp
    ((contextualStep_iff_step RelationEnv.empty aliasedLanguage aliased_aligned).mpr
      ⟨_, (Mettapedia.OSLF.MeTTaIL.ReferenceStep.checkStep_eq_some_iff _ aliasedLanguage (.rule 0 [] [])).mp
        (by decide +kernel)⟩)

/-- **Positive, a real presentation with an equation.** The presentation compiles, the moves of its compiled run from
each closed object term of its sort, at its place, are exactly the moves of its sorted theory, and among them are the
equation step from `A` to `B` and the sorted step from `B` to `C`. -/
theorem aliased_compiled : ∃ program, clausesOf aliasedLanguage (labelsOf aliasedLanguage) = .ok program ∧
    (∀ (s : ObjectTerm aliasedLanguage [] termSort) (w : Expr),
      Moves (premiseRelations RelationEnv.empty aliasedLanguage) program moves (placeRow [] termSort s.1) w ↔
        ∃ t : ObjectTerm aliasedLanguage [] termSort, w = placeRow [] termSort t.1 ∧
          ObjectMove RelationEnv.empty aliasedLanguage [] termSort s t) ∧
    Moves (premiseRelations RelationEnv.empty aliasedLanguage) program moves (placeRow [] termSort aTerm)
      (placeRow [] termSort bTerm) ∧
    Moves (premiseRelations RelationEnv.empty aliasedLanguage) program moves (placeRow [] termSort bTerm)
      (placeRow [] termSort cTerm) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf aliasedLanguage (labelsOf aliasedLanguage) = .ok program :=
    ⟨_, rfl⟩
  have compiled := fun (s : ObjectTerm aliasedLanguage [] termSort) (w : Expr) =>
    compiledMove_iff (signatures := []) aliased_valid aliased_choice aliased_aligned (empty_rows _ _)
      (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _) (typesRedexesOn_univ.mpr aliased_typesRedexes)
      aliased_onObjects (suppliesChoices_of_labels (labelsOf_supplied _)) computed (Set.mem_univ [])
      (Set.mem_univ termSort) (bindersClosed_univ _ _) (s := s) (w := w)
  exact ⟨program, computed, compiled,
    (compiled aObject (placeRow [] termSort bTerm)).mpr
      ⟨bObject, rfl,
        (.inr (.inl alias_step) : ObjectMove RelationEnv.empty aliasedLanguage [] termSort aObject bObject)⟩,
    (compiled bObject (placeRow [] termSort cTerm)).mpr
      ⟨cObject, rfl, (.inl fire_step : ObjectMove RelationEnv.empty aliasedLanguage [] termSort bObject cObject)⟩⟩

/-- **Positive.** `A` reaches `C` in the sorted GSLT of the presentation modulo its equations: `A` is equivalent to
`B`, which steps to `C`. -/
theorem aliased_reaches : ∃ u, Relation.ReflTransGen
      (objectGSLT (engineBasePremises RelationEnv.empty) aliasedLanguage [] termSort).Step aObject u ∧
    (objectEquations (engineBasePremises RelationEnv.empty) aliasedLanguage [] termSort).r u cObject := by
  have first : ObjectMove RelationEnv.empty aliasedLanguage [] termSort aObject bObject := Or.inr (Or.inl alias_step)
  have second : ObjectMove RelationEnv.empty aliasedLanguage [] termSort bObject cObject := Or.inl fire_step
  have path : Relation.ReflTransGen (ObjectMove RelationEnv.empty aliasedLanguage [] termSort) aObject cObject :=
    (Relation.ReflTransGen.single first).tail second
  exact objectMoves_iff.mp path

/-! ## ρ: a bare-variable side read only at its sort -/

/-- The authored ρ-calculus presentation, quoted. -/
def rhoLanguage : LanguageDef := module_language_view% RhoCalc.language.toOption

theorem rhoLanguage_loaded : RhoCalc.language.toOption = some rhoLanguage := by decide +kernel

/-- ρ's equational presentation: its grammar, with the laws of `PPar`, and `QuoteDrop`. -/
def rhoEquational : LanguageDef := { rhoLanguage with «rewrites» := [] }

def procSort : TypeExpr := .base "Proc"
def nameSort : TypeExpr := .base "Name"
def zeroProcess : Pattern := .apply "PZero" []
def quotedDrop : Pattern := .apply "NQuote" [.apply "PDrop" [zeroProcess]]
/-- `@0`, a name. -/
def quotedZero : Pattern := .apply "NQuote" [zeroProcess]
/-- `@(*@0)`, a name. -/
def quotedDropName : Pattern := .apply "NQuote" [.apply "PDrop" [quotedZero]]

/-- `@(*0)` is no term at any sort: `*` asks a name and `0` is a process. -/
theorem quotedDrop_untyped {language : LanguageDef} (sameTerms : language.terms = rhoLanguage.terms)
    (type : TypeExpr) : ¬ HasType language FreeTypeContext.empty [] quotedDrop type := by
  intro typed
  obtain ⟨quote, quoteMember, quoteLabel, -, -, quoteArguments⟩ := hasType_apply_inversion typed
  rw [sameTerms] at quoteMember
  simp only [rhoLanguage, List.mem_cons, List.not_mem_nil, or_false] at quoteMember
  rcases quoteMember with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at quoteLabel
  cases quoteArguments with
  | cons _ quoteExpected dropTyped _ =>
      simp only [parameterType?, Option.some.injEq] at quoteExpected
      subst quoteExpected
      obtain ⟨drop, dropMember, dropLabel, -, -, dropArguments⟩ := hasType_apply_inversion dropTyped
      rw [sameTerms] at dropMember
      simp only [rhoLanguage, List.mem_cons, List.not_mem_nil, or_false] at dropMember
      rcases dropMember with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at dropLabel
      cases dropArguments with
      | cons _ dropExpected zeroTyped _ =>
          simp only [parameterType?, Option.some.injEq] at dropExpected
          subst dropExpected
          obtain ⟨zero, zeroMember, zeroLabel, -, zeroSort, -⟩ := hasType_apply_inversion zeroTyped
          rw [sameTerms] at zeroMember
          simp only [rhoLanguage, List.mem_cons, List.not_mem_nil, or_false] at zeroMember
          rcases zeroMember with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem rho_valid : rhoEquational.validate = [] := by decide_cbv

theorem rho_choice : CollectionChoiceDeterministic rhoEquational :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem rho_aligned : ReferenceProfile rhoEquational := by
  unfold ReferenceProfile
  decide +kernel

theorem rho_onObjects : EquationsOnObjects [] rhoEquational Set.univ Set.univ where
  aligned := by
    intro equation member _ orientation
    simp only [rhoEquational, rhoLanguage, List.mem_singleton] at member
    subst member
    cases orientation <;> decide +kernel
  matchSorted := by
    intro equation member raw
    simp only [rhoEquational, rhoLanguage, List.mem_singleton] at member
    subst member
    exact orientationsMatchSorted_of_premiseFree raw rfl (by decide +kernel) (by decide +kernel)
  steps := by
    intro equation member
    simp only [rhoEquational, rhoLanguage, List.mem_singleton] at member
    subst member
    exact orientationStepsIn_of_premiseFree rfl
  plain := by decide +kernel
  distinct := by
    intro equation member _
    revert equation
    decide +kernel

/-- The compiled equation relation of ρ's equational presentation at the place of a closed object term. -/
theorem rho_relation {program : List Clause}
    (computed : clausesOf rhoEquational (labelsOf rhoEquational) = .ok program) {type : TypeExpr} {s : Pattern}
    (object : OpenPatternWellSorted rhoEquational FreeTypeContext.empty [] type s) {w : Expr} :
    Derives (premiseRelations RelationEnv.empty rhoEquational) program equationRelation (placeRow [] type s) w ↔
      ∃ t, w = encode t ∧ OpenPatternWellSorted rhoEquational FreeTypeContext.empty [] type t ∧
        (SortedEquationContextStep (engineBasePremises RelationEnv.empty) rhoEquational [] type s t ∨
          SortedEquationContextStep (engineBasePremises RelationEnv.empty) rhoEquational [] type t s) := by
  obtain ⟨rules, equationClauses, dataClauses, -⟩ := clausesOf_spec computed
  exact derives_equation_typed (signatures := []) rho_valid rho_choice rho_aligned (empty_rows _ _)
    (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _) (typesRedexesOn_of_ruleFree rfl Set.univ Set.univ)
    rules equationClauses dataClauses (suppliesChoices_of_labels (labelsOf_supplied _)) rho_onObjects (Set.mem_univ [])
    (bindersClosed_univ _ _) object

theorem quotedDropName_object :
    OpenPatternWellSorted rhoEquational FreeTypeContext.empty [] nameSort quotedDropName :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem quotedZero_object : OpenPatternWellSorted rhoEquational FreeTypeContext.empty [] nameSort quotedZero :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem zeroProcess_object : OpenPatternWellSorted rhoEquational FreeTypeContext.empty [] procSort zeroProcess :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- `QuoteDrop` at the root, at the sort `Name`: `@(*@0)` is `@0`. -/
theorem quoteDrop_step :
    SortedEquationContextStep (engineBasePremises RelationEnv.empty) rhoEquational [] nameSort quotedDropName
      quotedZero :=
  .inContext .hole (.here quotedDropName_object.1) (representationCompatible_apply "NQuote" "NQuote" _ _)
    (.inl ⟨0, .oriented (equation := rhoEquational.equations.head (by decide)) (orientation := .forward)
      (scope := BinderScope.empty)
      (initialBindings := [("N", quotedZero)]) (finalBindings := [("N", quotedZero)]) (List.Mem.head _) rfl
      quotedDropName_object (by decide +kernel) (.nil _) (ruleTyping_of_check (by decide +kernel))
      (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
      (by decide +kernel)⟩)

/-- **Positive: the bare-variable side at its sort.** At the sort `Name`, the compiled relation relates `@(*@0)` to
`@0`. -/
theorem quoteDrop_at_name : ∃ program, clausesOf rhoEquational (labelsOf rhoEquational) = .ok program ∧
    Derives (premiseRelations RelationEnv.empty rhoEquational) program equationRelation
      (placeRow [] nameSort quotedDropName) (encode quotedZero) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf rhoEquational (labelsOf rhoEquational) = .ok program :=
    ⟨_, rfl⟩
  exact ⟨program, computed, (rho_relation computed quotedDropName_object).mpr
    ⟨quotedZero, rfl, quotedZero_object, .inl quoteDrop_step⟩⟩

/-- **Positive: taken back at its sort.** At the sort `Name`, the compiled relation relates the name `@0` to
`@(*@0)`, reading the equation from its bare-variable side. -/
theorem quoteDrop_taken_back : ∃ program, clausesOf rhoEquational (labelsOf rhoEquational) = .ok program ∧
    Derives (premiseRelations RelationEnv.empty rhoEquational) program equationRelation
      (placeRow [] nameSort quotedZero) (encode quotedDropName) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf rhoEquational (labelsOf rhoEquational) = .ok program :=
    ⟨_, rfl⟩
  exact ⟨program, computed, (rho_relation computed quotedZero_object).mpr
    ⟨quotedDropName, rfl, quotedDropName_object, .inr quoteDrop_step⟩⟩

/-- **Positive: a process stays at its sort.** At the sort `Proc`, the compiled relation does not relate the process
`0` to `@(*0)`: the side `N` of `QuoteDrop` is read only at the sort `Name`. -/
theorem zero_stays_at_its_sort {program : List Clause}
    (computed : clausesOf rhoEquational (labelsOf rhoEquational) = .ok program) :
    ¬ Derives (premiseRelations RelationEnv.empty rhoEquational) program equationRelation
      (placeRow [] procSort zeroProcess) (encode quotedDrop) := by
  intro derived
  obtain ⟨t, same, object, -⟩ := (rho_relation computed zeroProcess_object).mp derived
  obtain rfl := RootRewritesOnTheStep.encode_injective same
  exact quotedDrop_untyped (language := rhoEquational) rfl procSort object.1

/-- **Negative, a fact of the permissive theory: the untyped congruence leaves the carrier.** The permissive equation
theory, which places a generator wherever one of its sides matches, relates the process `0` to `@(*0)`, a term of no
sort. -/
theorem quoteDrop_leaves_carrier :
    EquationStep RelationEnv.empty rhoLanguage zeroProcess quotedDrop ∧
      OpenPatternWellSorted rhoLanguage FreeTypeContext.empty [] procSort zeroProcess ∧
      ∀ type, ¬ OpenPatternWellSorted rhoLanguage FreeTypeContext.empty [] type quotedDrop := by
  have reverse : Mettapedia.OSLF.MeTTaIL.ReferenceStep.AuthoredEquation RelationEnv.empty rhoLanguage zeroProcess
      (applyBindingsScoped (captureSitesOf (rhoLanguage.equations.head (by decide)).right
        (rhoLanguage.equations.head (by decide)).premises) [("N", zeroProcess)] 0
        (rhoLanguage.equations.head (by decide)).left) :=
    .reverse (List.head_mem _) (by decide) (by decide +kernel) (.nil _)
  have instantiated : applyBindingsScoped (captureSitesOf (rhoLanguage.equations.head (by decide)).right
      (rhoLanguage.equations.head (by decide)).premises) [("N", zeroProcess)] 0
      (rhoLanguage.equations.head (by decide)).left = quotedDrop := by decide +kernel
  rw [instantiated] at reverse
  exact ⟨.inContext .hole (.inl reverse), checkOpenPatternWellSorted_sound (by decide +kernel),
    fun type object => quotedDrop_untyped rfl type object.1⟩

/-! ## UnivAlg -/

/-- The authored universal-algebra tower, quoted. -/
def univAlgLanguage : LanguageDef := module_language_view% UnivAlg.language.toOption

def elemSort : TypeExpr := .base "Elem"

/-- The variables of an equation's sides, each at the sort `Elem`. -/
def elemContext (equation : Equation) : List (String × TypeExpr) :=
  ((equation.left.schemaVariables ++ equation.right.schemaVariables).eraseDups).map fun schemaName =>
    (schemaName, elemSort)

/-- **The authored equations declare no sort, and their variables are sorted by their positions**: each at the one
sort `Elem`, the parameter sort of every operation of the tower. -/
theorem univAlg_inferred : ∀ e ∈ univAlgLanguage.equations, e.typeContext = elemContext e := by decide +kernel

/-- **Every authored equation is typed**, at its one sort `Elem`. -/
theorem univAlg_typed : ∀ e ∈ univAlgLanguage.equations,
    EquationSorts.equationSorts univAlgLanguage e = some [elemSort] := by decide +kernel

theorem univAlg_valid : univAlgLanguage.validate = [] := by decide_cbv

theorem univAlg_choice : CollectionChoiceDeterministic univAlgLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem univAlg_aligned : ReferenceProfile univAlgLanguage := by
  unfold ReferenceProfile
  decide +kernel

theorem univAlg_premiseFree : ∀ e ∈ univAlgLanguage.equations, e.premises = [] := by
  have empty : ∀ e ∈ univAlgLanguage.equations, e.premises.isEmpty = true := by decide +kernel
  exact fun e member => List.isEmpty_iff.mp (empty e member)

theorem univAlg_onObjects : EquationsOnObjects [] univAlgLanguage Set.univ Set.univ where
  aligned := by
    intro equation member _ orientation
    revert equation
    cases orientation <;> decide +kernel
  matchSorted := fun e member raw => orientationsMatchSorted_of_premiseFree raw (univAlg_premiseFree e member)
    (by revert e; decide +kernel) (by revert e; decide +kernel)
  steps := fun e member => orientationStepsIn_of_premiseFree (univAlg_premiseFree e member)
  plain := by decide +kernel
  distinct := by
    intro equation member _
    revert equation
    decide +kernel

/-- `Mult(1, 1)`. -/
def multOneOne : Pattern := .apply "Mult" [.apply "One" [], .apply "One" []]
def oneTerm : Pattern := .apply "One" []

theorem multOneOne_object : OpenPatternWellSorted univAlgLanguage FreeTypeContext.empty [] elemSort multOneOne :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem oneTerm_object : OpenPatternWellSorted univAlgLanguage FreeTypeContext.empty [] elemSort oneTerm :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- **Positive: the authored UnivAlg, sorted by positions.** At the sort `Elem`, the compiled relation of the authored
module, which declares no sort for any variable, relates `Mult(1, 1)` to `1` by `Mult x One = x`, whose side `x` is a
bare variable. -/
theorem univAlg_absorbs_one : ∃ program, clausesOf univAlgLanguage (labelsOf univAlgLanguage) = .ok program ∧
    Derives (premiseRelations RelationEnv.empty univAlgLanguage) program equationRelation
      (placeRow [] elemSort multOneOne) (encode oneTerm) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf univAlgLanguage (labelsOf univAlgLanguage) = .ok program :=
    ⟨_, rfl⟩
  obtain ⟨rules, equationClauses, dataClauses, -⟩ := clausesOf_spec computed
  have step : SortedEquationContextStep (engineBasePremises RelationEnv.empty) univAlgLanguage [] elemSort
      multOneOne oneTerm :=
    .inContext .hole (.here multOneOne_object.1) (representationCompatible_apply "Mult" "One" _ _)
      (.inl ⟨0, .oriented (equation := univAlgLanguage.equations[5]'(by decide)) (orientation := .forward)
        (scope := BinderScope.empty)
        (initialBindings := [("x", oneTerm)]) (finalBindings := [("x", oneTerm)]) (List.getElem_mem _) rfl
        multOneOne_object (by decide +kernel) (.nil _) (ruleTyping_of_check (by decide +kernel))
        (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
        (by decide +kernel)⟩)
  exact ⟨program, computed, (derives_equation_typed (signatures := []) univAlg_valid univAlg_choice
    univAlg_aligned (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _)
    (typesRedexesOn_of_ruleFree rfl Set.univ Set.univ) rules equationClauses dataClauses
    (suppliesChoices_of_labels (labelsOf_supplied _)) univAlg_onObjects (Set.mem_univ []) (bindersClosed_univ _ _)
    multOneOne_object).mpr ⟨oneTerm, rfl, oneTerm_object, .inl step⟩⟩

/-! ## A one-sided name chosen by a guarded generator -/

/-- Chaos at a sort: `PChaos` and a wrapped bag of processes. -/
def chaosLanguage : LanguageDef :=
  { «name» := "sortedChaos", «types» := ["Proc"]
    «terms» := [{ label := "PChaos", category := "Proc", params := [], syntaxPattern := [] },
      { label := "PPar", category := "Proc", params := [.simple "ps" (.collection .hashBag procSort)],
        syntaxPattern := [], collectionRepresentation := .wrapped }]
    «equations» := [{ EquationRules.Controls.chaos with typeContext := [("P", procSort)] }], «rewrites» := [] }

def chaosTerm : Pattern := .apply "PChaos" []

/-- `PPar {PChaos, value}`. -/
def chaosWith (value : Pattern) : Pattern :=
  .apply "PPar" [.collection .hashBag [chaosTerm, value] none]

theorem chaosTerm_object : OpenPatternWellSorted chaosLanguage FreeTypeContext.empty [] procSort chaosTerm :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem chaosWithChaos_object :
    OpenPatternWellSorted chaosLanguage FreeTypeContext.empty [] procSort (chaosWith chaosTerm) :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- A parallel composition with an element that is no process of the presentation is no term. -/
theorem chaosWith_untyped {value : Pattern}
    (notProcess : ¬ HasType chaosLanguage FreeTypeContext.empty [] value procSort) (type : TypeExpr) :
    ¬ HasType chaosLanguage FreeTypeContext.empty [] (chaosWith value) type := by
  intro typed
  obtain ⟨par, parMember, parLabel, -, -, parArguments⟩ := hasType_apply_inversion typed
  simp only [chaosLanguage, List.mem_cons, List.not_mem_nil, or_false] at parMember
  rcases parMember with rfl | rfl <;> simp at parLabel
  cases parArguments with
  | cons _ expected bagTyped _ =>
      simp only [parameterType?, Option.some.injEq] at expected
      subst expected
      rcases hasType_collection_inversion bagTyped with ⟨_, sameType, elements⟩ | ⟨_, _, _, _, _, sameType, _⟩
      · obtain ⟨-, rfl⟩ := TypeExpr.collection.inj sameType
        exact notProcess
          ((Mettapedia.GSLT.LanguageDef.BagNormalForm.elementsHaveType_iff (language := chaosLanguage)).mp elements
            value (by simp))
      · cases sameType

theorem stray_untyped : ¬ HasType chaosLanguage FreeTypeContext.empty [] (.apply "u" []) procSort := by
  intro typed
  obtain ⟨rule, member, label, -, -, -⟩ := hasType_apply_inversion typed
  simp only [chaosLanguage, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp at label

theorem literal_untyped : ¬ HasType chaosLanguage FreeTypeContext.empty [] (.fvar "P") procSort := by
  intro typed
  cases typed with
  | fvar lookup => simp [FreeTypeContext.empty] at lookup

theorem chaos_valid : chaosLanguage.validate = [] := by decide_cbv

theorem chaos_choice : CollectionChoiceDeterministic chaosLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem chaos_aligned : ReferenceProfile chaosLanguage := by
  unfold ReferenceProfile
  decide +kernel

theorem chaos_onObjects : EquationsOnObjects [] chaosLanguage Set.univ Set.univ where
  aligned := by
    intro equation member _ orientation
    simp only [chaosLanguage, List.mem_singleton] at member
    subst member
    cases orientation <;> decide +kernel
  matchSorted := by
    intro equation member raw
    simp only [chaosLanguage, List.mem_singleton] at member
    subst member
    exact orientationsMatchSorted_of_premiseFree raw rfl (by decide +kernel) (by decide +kernel)
  steps := by
    intro equation member
    simp only [chaosLanguage, List.mem_singleton] at member
    subst member
    exact orientationStepsIn_of_premiseFree rfl
  plain := by decide +kernel
  distinct := by
    intro equation member _
    revert equation
    decide +kernel

/-- The supply of the chaos runs: the constructors' labels and a stray label `u`. -/
def chaosSupply : List String := labelsOf chaosLanguage ++ ["u"]

/-- The compiled equation relation of chaos at the place of a closed object term. -/
theorem chaos_relation {program : List Clause} (computed : clausesOf chaosLanguage chaosSupply = .ok program)
    {type : TypeExpr} {s : Pattern} (object : OpenPatternWellSorted chaosLanguage FreeTypeContext.empty [] type s)
    {w : Expr} :
    Derives (premiseRelations RelationEnv.empty chaosLanguage) program equationRelation (placeRow [] type s) w ↔
      ∃ t, w = encode t ∧ OpenPatternWellSorted chaosLanguage FreeTypeContext.empty [] type t ∧
        (SortedEquationContextStep (engineBasePremises RelationEnv.empty) chaosLanguage [] type s t ∨
          SortedEquationContextStep (engineBasePremises RelationEnv.empty) chaosLanguage [] type t s) := by
  obtain ⟨rules, equationClauses, dataClauses, -⟩ := clausesOf_spec computed
  exact derives_equation_typed (signatures := []) chaos_valid chaos_choice chaos_aligned (empty_rows _ _)
    (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _) (typesRedexesOn_of_ruleFree rfl Set.univ Set.univ)
    rules equationClauses dataClauses
    (suppliesChoices_of_labels fun rule member => List.mem_append_left _ (labelsOf_supplied _ rule member))
    chaos_onObjects (Set.mem_univ []) (bindersClosed_univ _ _) object

/-- **Positive: a one-sided name chosen by a guarded generator.** Taken back from `PChaos`, the compiled relation
chooses the process `PChaos` for `P`, relating `PChaos` to `PPar {PChaos, PChaos}`. -/
theorem chaos_chooses_a_process : ∃ program, clausesOf chaosLanguage chaosSupply = .ok program ∧
    Derives (premiseRelations RelationEnv.empty chaosLanguage) program equationRelation
      (placeRow [] procSort chaosTerm) (encode (chaosWith chaosTerm)) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf chaosLanguage chaosSupply = .ok program := ⟨_, rfl⟩
  have step : SortedEquationContextStep (engineBasePremises RelationEnv.empty) chaosLanguage [] procSort
      (chaosWith chaosTerm) chaosTerm :=
    .inContext .hole (.here chaosWithChaos_object.1) (representationCompatible_apply "PPar" "PChaos" _ _)
      (.inl ⟨0, .oriented (equation := chaosLanguage.equations.head (by decide)) (orientation := .forward)
        (scope := BinderScope.empty)
        (initialBindings := [("P", chaosTerm)]) (finalBindings := [("P", chaosTerm)]) (List.Mem.head _) rfl
        chaosWithChaos_object (by decide +kernel) (.nil _) (ruleTyping_of_check (by decide +kernel))
        (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
        (by decide +kernel)⟩)
  exact ⟨program, computed, (chaos_relation computed chaosTerm_object).mpr
    ⟨chaosWith chaosTerm, rfl, chaosWithChaos_object, .inr step⟩⟩

/-- **Negative: the guard rejects a stray label.** Even with `u` in the supply, the compiled relation does not relate
`PChaos` to `PPar {PChaos, u}`: the chosen value must be an object term of `Proc`, and `u` is none. -/
theorem chaos_guard_rejects_stray {program : List Clause}
    (computed : clausesOf chaosLanguage chaosSupply = .ok program) :
    ¬ Derives (premiseRelations RelationEnv.empty chaosLanguage) program equationRelation
      (placeRow [] procSort chaosTerm) (encode (chaosWith (.apply "u" []))) := by
  intro derived
  obtain ⟨t, same, object, -⟩ := (chaos_relation computed chaosTerm_object).mp derived
  obtain rfl := RootRewritesOnTheStep.encode_injective same
  exact chaosWith_untyped stray_untyped procSort object.1

/-- **Negative: the guard rejects the name itself.** The compiled relation does not relate `PChaos` to
`PPar {PChaos, P}`: the orientation that would produce `P` leaves it unbound, and is read nowhere. -/
theorem chaos_guard_rejects_literal {program : List Clause}
    (computed : clausesOf chaosLanguage chaosSupply = .ok program) :
    ¬ Derives (premiseRelations RelationEnv.empty chaosLanguage) program equationRelation
      (placeRow [] procSort chaosTerm) (encode (chaosWith (.fvar "P"))) := by
  intro derived
  obtain ⟨t, same, object, -⟩ := (chaos_relation computed chaosTerm_object).mp derived
  obtain rfl := RootRewritesOnTheStep.encode_injective same
  exact chaosWith_untyped literal_untyped procSort object.1

/-- **Negative, a fact of the permissive theory: a value chosen without a sort leaves the carrier.** The permissive
equation theory relates `PPar {PChaos, u}` to `PChaos`, so `PChaos` is equivalent to a term of no sort. -/
theorem chaos_choice_leaves_carrier :
    EquationStep RelationEnv.empty chaosLanguage (chaosWith (.apply "u" [])) chaosTerm ∧
      ∀ type, ¬ OpenPatternWellSorted chaosLanguage FreeTypeContext.empty [] type (chaosWith (.apply "u" [])) := by
  have forward : Mettapedia.OSLF.MeTTaIL.ReferenceStep.AuthoredEquation RelationEnv.empty chaosLanguage
      (chaosWith (.apply "u" []))
      (applyBindingsScoped (captureSitesOf (chaosLanguage.equations.head (by decide)).left
        (chaosLanguage.equations.head (by decide)).premises) [("P", .apply "u" [])] 0
        (chaosLanguage.equations.head (by decide)).right) :=
    .forward (List.head_mem _) (by decide) (by decide +kernel) (.nil _)
  have instantiated : applyBindingsScoped (captureSitesOf (chaosLanguage.equations.head (by decide)).left
      (chaosLanguage.equations.head (by decide)).premises) [("P", .apply "u" [])] 0
      (chaosLanguage.equations.head (by decide)).right = chaosTerm := by decide +kernel
  rw [instantiated] at forward
  exact ⟨.inContext .hole (.inl forward), fun type object => chaosWith_untyped stray_untyped type object.1⟩

/-- **Negative, a fact of the permissive theory: a name read as itself leaves the carrier.** Read from `PChaos`, the
permissive orientation that produces `PPar {PChaos, P}` reads the name `P` nothing binds as itself, a term of no
sort in the empty context. -/
theorem chaos_literal_leaves_carrier :
    EquationStep RelationEnv.empty chaosLanguage chaosTerm (chaosWith (.fvar "P")) ∧
      ∀ type, ¬ OpenPatternWellSorted chaosLanguage FreeTypeContext.empty [] type (chaosWith (.fvar "P")) := by
  have reverse : Mettapedia.OSLF.MeTTaIL.ReferenceStep.AuthoredEquation RelationEnv.empty chaosLanguage chaosTerm
      (applyBindingsScoped (captureSitesOf (chaosLanguage.equations.head (by decide)).right
        (chaosLanguage.equations.head (by decide)).premises) [] 0 (chaosLanguage.equations.head (by decide)).left) :=
    .reverse (List.head_mem _) (by decide) (by decide +kernel) (.nil _)
  have instantiated : applyBindingsScoped (captureSitesOf (chaosLanguage.equations.head (by decide)).right
      (chaosLanguage.equations.head (by decide)).premises) [] 0 (chaosLanguage.equations.head (by decide)).left =
      chaosWith (.fvar "P") := by decide +kernel
  rw [instantiated] at reverse
  exact ⟨.inContext .hole (.inl reverse), fun type object => chaosWith_untyped literal_untyped type object.1⟩

end Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls

#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.aliased_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.aliased_reaches
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.quoteDrop_at_name
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.quoteDrop_taken_back
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.zero_stays_at_its_sort
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.quoteDrop_leaves_carrier
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.univAlg_inferred
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.univAlg_typed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.univAlg_absorbs_one
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.chaos_chooses_a_process
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.chaos_guard_rejects_stray
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.chaos_guard_rejects_literal
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.chaos_choice_leaves_carrier
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls.chaos_literal_leaves_carrier
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.matchRel_typed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.labels_of_hasType
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.sortedDerivedInstance_object_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.orientationsMatchSorted_of_premiseFree
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.triple_sorted
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.sorted_triple
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.converse_sorted
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.generator_typed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.generator_derives
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.binderPrefix_declared
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.focus_inContext
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.bindersClosed_collectionFree
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.derives_equation_typed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.compiledMove_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.objectMoveCorrespondence
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.objectMoves_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.compiledReach_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.compiledReach_rows
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.onObjects_of_readPlainly
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquations.suppliesChoices_of_readPlainly
