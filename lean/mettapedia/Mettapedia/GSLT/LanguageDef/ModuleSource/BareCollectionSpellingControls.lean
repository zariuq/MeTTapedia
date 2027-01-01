module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
public import Mettapedia.GSLT.Compilation.Uniform.EquationRules
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepInputAgreement

import all Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
import all Mettapedia.GSLT.Compilation.Uniform.EquationRules
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Controls: the applied spelling of a bare collection

Each control reads an authored `.module` file twice: as elaborated, and as written (`writtenLanguage`: the declarations
of its entry theory before the representation of its terms is decided).

* **A rule that was dead and now fires.** `CollectionPetri` declares the marking constructor `MarkingBag` bare and
  writes `ConsumeAB : (MarkingBag {(A), (B), ...rest}) ~> (MarkingBag {(C), (D), ...rest})`. As written the rule
  matches no object term (`written_consumeAB_dead`), and the compiled program of the rules as written derives no step
  from the marking `{A, B}` (`written_not_compiled`). Elaborated, the rule is `{A, B, ...rest} ~> {C, D, ...rest}`
  (`petri_unwraps_written`), and the compiled program derives exactly the reference steps from `{A, B}`, among them
  the step to `{C, D}` (`petri_compiled`).
* **An equation that was untyped and is now typed and compiled.** `BinaryCollectionJoin` replaces a monoid's binary
  operation by the bare word constructor `Word . xs:Vec(Item)`, which writes the unit law as
  `(Word [x, (One)]) == x`. As written it has no typing at any sort (`written_unit_untyped`) and the compiler refuses
  the language (`written_refused`). Elaborated, the law is `[x, One] = x`, typed at `Item` (`unit_typed`), and the
  language compiles (`join_compiles`).
* **A genuine constructor application is kept.** `CollectionNestedOutputPetri` applies the wrapped constructors
  `Flow` and `View` to collections; elaboration keeps both applications and unwraps only the bare `Tokens`
  (`nested_keeps_applications`).
* **Nothing is lost.** Each of the three, as written, is spelling separated (`petri_separated`, `join_separated`,
  `nested_separated`), so every sorted step of it is one of its elaboration (`BareCollectionSpelling`); for
  `CollectionPetri` every reference step from an object term is too (`petri_written_steps_kept`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../../../metta/gslt/module/CollectionPetri.module"
#module_file "../../../../../../metta/gslt/module/BinaryCollectionJoin.module"
#module_file "../../../../../../metta/gslt/module/CollectionNestedOutputPetri.module"

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpellingControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (matchPattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (bareLabels unwrap unwrapLanguage)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext OpenPatternWellSorted checkOpenPatternWellSorted_sound)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope EquationTyping)
open Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)
open Mettapedia.GSLT.Compilation.Uniform
open DemandTransformation (Derives)
open DemandRules (premiseRelations stepRelation)
open EquationRules (clausesOf clausesOf_spec)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## A rule that was dead and now fires -/

def petri : LanguageDef.Source := module_language_view% CollectionPetri.language.toOption

theorem petri_loaded : CollectionPetri.language.toOption = some petri := by decide +kernel

def petriWritten : LanguageDef.Source :=
  module_language_view% (writtenLanguage CollectionPetri.library CollectionPetri.module)

theorem petriWritten_loaded :
    writtenLanguage CollectionPetri.library CollectionPetri.module = some petriWritten := by decide +kernel

/-- The elaborated grammar with the rules as written, and their inferred sorts. -/
def petriAsWritten : LanguageDef.Source :=
  { petri with
    «rewrites» := petriWritten.rewrites.zipWith (fun written elaborated =>
      { written with typeContext := elaborated.typeContext }) petri.rewrites }

/-- **The elaborated rules are the written rules unwrapped.** -/
theorem petri_unwraps_written : unwrapLanguage petriAsWritten = petri := by decide +kernel

theorem petri_valid : petri.validate = [] := by decide_cbv

theorem petri_bare : bareLabels petri = [("MarkingBag", .hashBag)] := by decide +kernel

/-- The rule as written. -/
def writtenConsumeAB : RewriteRule := petriWritten.rewrites.head (by decide +kernel)

theorem writtenConsumeAB_left : writtenConsumeAB.left =
    .apply "MarkingBag" [.collection .hashBag [.apply "A" [], .apply "B" []] (some "rest")] := by
  decide +kernel

/-- **Negative, before.** The rule as written matches no object term of the language: its left side applies the bare
constructor `MarkingBag`. -/
theorem written_consumeAB_dead {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr} {term : Pattern}
    (object : OpenPatternWellSorted petri free bound type term) :
    matchPattern writtenConsumeAB.left term = [] :=
  matchPattern_eq_nil_of_appliesBare (bare := bareLabels petri) (by decide +kernel)
    (hasType_appliesBare petri_valid object.1)

/-- The marking `{A, B}`. -/
def marking : Pattern := .collection .hashBag [.apply "A" [], .apply "B" []] none

/-- The marking `{C, D}`. -/
def consumed : Pattern := .collection .hashBag [.apply "C" [], .apply "D" []] none

theorem marking_object : OpenPatternWellSorted petri FreeTypeContext.empty [] (.base "Marking") marking :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem petriAsWritten_valid : petriAsWritten.validate = [] := by decide_cbv

/-- **Negative, before, compiled.** The compiled program of the rules as written derives no step from `{A, B}`: every
compiled step is a reference step, and no rule as written matches the marking. -/
theorem written_not_compiled : ∃ program, clausesOf petriAsWritten [] = .ok program ∧
    ∀ w : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.Expr, ¬ Derives (premiseRelations RelationEnv.empty petriAsWritten) program stepRelation
      (encode marking) w := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf petriAsWritten [] = .ok program := ⟨_, rfl⟩
  refine ⟨program, computed, fun w derived => ?_⟩
  obtain ⟨t, -, step⟩ := (DemandRules.derives_step_iff (EquationRules.Controls.empty_dataRows _)
    (EquationRules.LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide +kernel) _) (by decide +kernel)).mp derived
  obtain ⟨rule, member, initial, -, -, matched, -⟩ :=
    (StepPremises.step_iff (by decide +kernel :
      ∀ rule ∈ petriAsWritten.rewrites, StepPremises.captureCompatible rule = true)).mp step
  have every : ∀ rule ∈ petriAsWritten.rewrites, appliesBare (bareLabels petriAsWritten) rule.left = true := by
    decide +kernel
  have applies := every rule member
  have free : appliesBare (bareLabels petriAsWritten) marking = false := by decide +kernel
  have none := matchPattern_eq_nil_of_appliesBare applies free
  rw [← Mettapedia.OSLF.MeTTaIL.MatchSpec.matchPattern_iff_matchRel, none] at matched
  exact List.not_mem_nil matched

/-- The two inspections preserve the bindings and reduct of every match at this marking. -/
theorem marking_agrees (t : Pattern) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.Step RelationEnv.empty petri marking t ↔
      Step RelationEnv.empty petri marking t :=
  Mettapedia.OSLF.MeTTaIL.ReferenceStep.fixed_iff_step_of_transfers
    (by decide +kernel) (by decide +kernel) RelationEnv.empty t

/-- **Positive, after.** The compiled program of the elaborated language derives exactly the reference steps from
`{A, B}`, and among them the step `ConsumeAB` takes to `{C, D}`. -/
theorem petri_compiled : ∃ program, clausesOf petri [] = .ok program ∧
    (∀ w : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.Expr, Derives (premiseRelations RelationEnv.empty petri) program stepRelation (encode marking) w ↔
      ∃ t, w = encode t ∧ Step RelationEnv.empty petri marking t) ∧
    Derives (premiseRelations RelationEnv.empty petri) program stepRelation (encode marking) (encode consumed) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf petri [] = .ok program := ⟨_, rfl⟩
  have correspondence := fun w : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.Expr =>
    DemandRules.derives_step_iff (s := marking) (w := w) (EquationRules.Controls.empty_dataRows _)
    (EquationRules.LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide +kernel) _) (by decide +kernel)
  have publicStep := fun w => (correspondence w).trans (exists_congr fun t =>
    and_congr Iff.rfl (marking_agrees t))
  refine ⟨program, computed, publicStep, (publicStep _).mpr ⟨_, rfl,
    .rule 0 [("rest", .collection .hashBag [] none)] [], ?_⟩⟩
  exact (Mettapedia.OSLF.MeTTaIL.ReferenceStep.checkStep_eq_some_iff RelationEnv.empty petri _).mp
    (by decide +kernel)

/-- **Nothing is lost.** The rules as written are spelling separated. -/
theorem petri_separated : SpellingSeparated petriAsWritten := spellingSeparated_of_check (by decide +kernel)

/-- **Nothing is lost on object terms.** The rules as written type their redexes, vacuously, so every reference step of
the language as written from an object term is a reference step of the elaborated language. -/
theorem petri_written_steps_kept {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern} (object : OpenPatternWellSorted petriAsWritten free bound type source)
    (step : Mettapedia.OSLF.MeTTaIL.ContextualStep.Step SortedRewritingControls.base petriAsWritten source target) :
    Mettapedia.OSLF.MeTTaIL.ContextualStep.Step SortedRewritingControls.base petri source target := by
  have every : ∀ rule ∈ petriAsWritten.rewrites, appliesBare (bareLabels petriAsWritten) rule.left = true := by
    decide +kernel
  have kept := step_unwrapLanguage (signatures := []) (contexts := Set.univ) petriAsWritten_valid
    (WellSorted.collectionChoiceDeterministic_of_check (by decide +kernel))
    (SortedRewritingControls.base_sorted _ _)
    (fun rule member => ruleTypesRedexes_of_appliesBare petriAsWritten_valid (every rule member)) petri_separated
    (fun bindings premise => Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises_language_independent
      RelationEnv.empty _ _ bindings premise) (Set.mem_univ bound) object step
  rwa [petri_unwraps_written] at kept

/-! ## An equation that was untyped and is now typed and compiled -/

def join : LanguageDef.Source := module_language_view% BinaryCollectionJoin.language.toOption

set_option maxHeartbeats 4000000 in
private def joinRows : LanguageDef.Source := module_language_view%
  ((withEntry BinaryCollectionJoin.library BinaryCollectionJoin.module CheckedViews.rows).toOption)

theorem join_loaded : BinaryCollectionJoin.language.toOption = some join := by
  have source : (withEntry BinaryCollectionJoin.library BinaryCollectionJoin.module CheckedViews.rows).toOption =
      some joinRows := by decide +kernel
  have sorted : CheckedViews.readOutput joinRows = some (join,[]) := by decide +kernel
  exact (CheckedViews.of_rows source sorted).1

def joinWritten : LanguageDef.Source :=
  module_language_view% (writtenLanguage BinaryCollectionJoin.library BinaryCollectionJoin.module)

set_option maxHeartbeats 4000000 in
theorem joinWritten_loaded :
    writtenLanguage BinaryCollectionJoin.library BinaryCollectionJoin.module = some joinWritten := by decide +kernel

/-- The elaborated equations with their sides as written, and their inferred sorts. -/
def joinAsWritten : LanguageDef.Source :=
  { join with «equations» := join.equations.map fun equation =>
      match joinWritten.equations.find? (·.name == equation.name) with
      | some written => { equation with premises := written.premises, left := written.left, right := written.right }
      | none => equation }

/-- **The elaborated equations are the written ones unwrapped.** -/
theorem join_unwraps_written : unwrapLanguage joinAsWritten = join := by decide_cbv

theorem join_valid : join.validate = [] := by decide_cbv

/-- The unit law as written. -/
def writtenUnit : Equation := joinAsWritten.equations.head (by decide_cbv)

theorem writtenUnit_sides : writtenUnit.left = .apply "Word" [.collection .vec [.fvar "x", .apply "One" []] none] ∧
    writtenUnit.right = .fvar "x" ∧ writtenUnit.typeContext = [("x", .base "Item")] := by
  decide_cbv

/-- **Negative, before.** The unit law as written has no typing at any sort and scope. -/
theorem written_unit_untyped (scope : BinderScope) (type : TypeExpr) :
    ¬ EquationTyping joinAsWritten writtenUnit scope type :=
  not_equationTyping_of_appliesBare (by decide_cbv) (.inl (by decide_cbv))

/-- **Negative, before, compiled.** The compiler refuses the equations as written. -/
theorem written_refused :
    clausesOf joinAsWritten.eraseBinderMetadata [] = .error (.equationUntyped "Monoid:equation:1@0") :=
  EquationRules.Controls.eq_error_of_refusalOf (by decide_cbv)

/-- The unit law, elaborated. -/
def unit : Equation := join.equations.head (by decide_cbv)

theorem unit_sides : unit.left = .collection .vec [.fvar "x", .apply "One" []] none ∧ unit.right = .fvar "x" := by
  decide_cbv

/-- **Positive, after.** The elaborated unit law is typed at `Item`. -/
theorem unit_typed : EquationTyping join unit BinderScope.empty (.base "Item") :=
  SortedRewriting.equationTyping_of_check (by decide_cbv)

theorem unit_sorts : EquationSorts.equationSorts join.eraseBinderMetadata unit.eraseBinderMetadata =
    some [.base "Item"] := by
  decide_cbv

/-- **Positive, after, compiled.** The elaborated language compiles, with every equation typed. -/
theorem join_compiles : (clausesOf join.eraseBinderMetadata []).isOk = true := by decide_cbv

theorem join_separated : SpellingSeparated joinAsWritten := spellingSeparated_of_check (by decide_cbv)

/-! ## A genuine constructor application is kept -/

def nested : LanguageDef.Source := module_language_view% CollectionNestedOutputPetri.language.toOption

theorem nested_loaded : CollectionNestedOutputPetri.language.toOption = some nested := by decide +kernel

def nestedWritten : LanguageDef.Source :=
  module_language_view% (writtenLanguage CollectionNestedOutputPetri.library CollectionNestedOutputPetri.module)

theorem nestedWritten_loaded :
    writtenLanguage CollectionNestedOutputPetri.library CollectionNestedOutputPetri.module = some nestedWritten := by
  decide +kernel

/-- **Negative control.** `Flow` and `View` are not bare, so their applications to collections are kept, in the left
side and in the premise; only the bare `Tokens` is unwrapped. -/
theorem nested_keeps_applications :
    bareLabels nested = [("Tokens", .hashBag)] ∧
      (nestedWritten.rewrites.map (·.premises)) = (nested.rewrites.map (·.premises)) ∧
      (nestedWritten.rewrites.map (·.left)) =
        [.apply "Flow" [.apply "Tokens" [.collection .hashBag [.apply "A" []] (some "rest")]]] ∧
      (nested.rewrites.map (·.left)) = [.apply "Flow" [.collection .hashBag [.apply "A" []] (some "rest")]] := by
  decide +kernel

theorem nested_separated : SpellingSeparated { nested with «rewrites» := nestedWritten.rewrites } :=
  spellingSeparated_of_check (by decide +kernel)

#print axioms petri_unwraps_written
#print axioms written_consumeAB_dead
#print axioms written_not_compiled
#print axioms petri_compiled
#print axioms petri_separated
#print axioms petri_written_steps_kept
#print axioms join_unwraps_written
#print axioms written_unit_untyped
#print axioms written_refused
#print axioms unit_typed
#print axioms unit_sorts
#print axioms join_compiles
#print axioms join_separated
#print axioms nested_keeps_applications
#print axioms nested_separated

end Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpellingControls

end
