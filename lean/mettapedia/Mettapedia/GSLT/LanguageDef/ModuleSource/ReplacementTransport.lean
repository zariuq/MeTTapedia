module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTyping

/-!
# Whole-pattern typing transport for named constructor replacements

The action is `InterpretationAgreement.specPattern plan`, proved equal to the
`DerivedSigMor`-backed `SourceInterpretation.ofReplacement` action on every
arity-well-formed pattern. Local signature facts suffice for all terms,
binders, explicit substitutions and bare collection carriers.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransport

open Mettapedia.OSLF.MeTTaIL.Syntax WellSorted
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement

theorem named_bare_iff {old new : GrammarRule}
    (plan : ReplacementPlan old new) (named : namedArguments? old new = true) :
    UsesBareCollection new ↔ UsesBareCollection old := by
  have same := (plan_named_compatible plan named).1
  rw [← usesBareCollection?_eq_true_iff, ← usesBareCollection?_eq_true_iff, same]

theorem named_bare_shape {old new : GrammarRule}
    (plan : ReplacementPlan old new) (named : namedArguments? old new = true)
    {parameter : String} {kind : CollType} {element : TypeExpr}
    (shape : old.bareParams = [.simple parameter (.collection kind element)]) :
    ∃ name, new.bareParams = [.simple name (.collection kind element)] := by
  have oldShape := (GrammarRule.bareParams_cons_iff _ _ _).mp shape
  obtain ⟨name, newKind, newElement, newShape⟩ :=
    (named_bare_iff plan named).mpr ⟨parameter, kind, element, shape⟩
  have newParams := (GrammarRule.bareParams_cons_iff _ _ _).mp newShape
  obtain ⟨previous, selected, compatible⟩ :=
    (plan_named_compatible plan named).2 (.simple name (.collection newKind newElement))
      (by rw [newParams.2]; exact List.mem_cons_self)
  have member := List.mem_of_getElem? selected
  rw [oldShape.2] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst previous
  have types := compatibleParameter_type compatible
  simp only [parameterType?, Option.some.injEq] at types
  cases TypeExpr.collection.inj types with
  | intro kindEq elementEq =>
    exact ⟨name, kindEq ▸ elementEq ▸ newShape⟩

theorem representation_preserved {old new : GrammarRule} (plan : ReplacementPlan old new)
    (parameter : TermParam) (pattern : Pattern)
    (represented : MatchesParameterRepresentation parameter pattern) :
    MatchesParameterRepresentation parameter (specPattern plan pattern) := by
  cases parameter with
  | simple => trivial
  | abstractionNamed binder name type =>
    obtain ⟨label, body, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp represented
    exact (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mpr
      ⟨label, specPattern plan body, by rw [specPattern]⟩
  | multiAbstractionNamed binders name type =>
    obtain ⟨arity, labels, body, rfl⟩ :=
      (matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp represented
    exact (matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mpr
      ⟨arity, labels, specPattern plan body, by rw [specPattern]⟩

/-- Per-declaration membership and uniqueness, rather than a supplied
whole-term preservation theorem. The actual producer supplies these facts. -/
structure Signature (source target : LanguageDef.Source) (old new : GrammarRule) : Prop where
  selected : old ∈ source.terms
  unique : ∀ rule ∈ source.terms, rule.label = old.label → rule = old
  replaced : renameUnitReferences old.label new.label new ∈ target.terms
  retained : ∀ rule ∈ source.terms, rule.label ≠ old.label →
    renameUnitReferences old.label new.label rule ∈ target.terms

variable {source target : LanguageDef.Source} {old new : GrammarRule}

mutual
  theorem typed (signature : Signature source target old new)
      (plan : ReplacementPlan old new) (named : namedArguments? old new = true)
      {free : FreeTypeContext} (bound : List TypeExpr) {pattern : Pattern} {type : TypeExpr}
      (original : HasType source free bound pattern type) :
      HasType target free bound (specPattern plan pattern) type := by
    cases original with
    | bvar found => simpa only [specPattern] using (HasType.bvar (language := target) found)
    | fvar found => simpa only [specPattern] using (HasType.fvar (language := target) found)
    | @constructor bound rule arguments member notBare argumentsTyped =>
      have mapped := arguments_typed signature plan named bound argumentsTyped
      by_cases selected : rule.label = old.label
      · have same := signature.unique rule member selected
        subst rule
        have newNotBare : ¬ UsesBareCollection new := fun bare =>
          notBare ((named_bare_iff plan named).mp bare)
        have packed := planArgAction_typed plan mapped
        have result : HasType target free bound
            (.apply new.label (planArgAction plan (arguments.map (specPattern plan))))
            (.base new.category) :=
          .constructor (rule := renameUnitReferences old.label new.label new) signature.replaced newNotBare packed
        simpa only [specPattern, ↓reduceIte, plan.category_eq] using result
      · have result : HasType target free bound
            (.apply rule.label (arguments.map (specPattern plan)))
            (.base rule.category) :=
          .constructor (rule := renameUnitReferences old.label new.label rule) (signature.retained rule member selected) notBare mapped
        simpa only [specPattern, ite_eq_right selected] using result
    | @lambda bound binder body domain codomain bodyTyped =>
      simpa only [specPattern] using
        (HasType.lambda (binder := binder) (typed signature plan named (domain :: bound) bodyTyped))
    | @multiLambda bound arity binders body domain codomain bodyTyped =>
      simpa only [specPattern] using
        (HasType.multiLambda (binders := binders) (typed signature plan named (List.replicate arity domain ++ bound) bodyTyped))
    | @subst bound body replacement domain codomain bodyTyped replacementTyped =>
      simpa only [specPattern] using
        (HasType.subst (typed signature plan named (domain :: bound) bodyTyped) (typed signature plan named bound replacementTyped))
    | @collection bound kind elements rest elementType elementsTyped =>
      simpa only [specPattern] using
        (HasType.collection (collectionType := kind) (rest := rest) (elements_typed signature plan named bound elementsTyped))
    | @collectionConstructor bound rule parameter kind elements rest element member shape elementsTyped =>
      have mapped := elements_typed signature plan named bound elementsTyped
      by_cases selected : rule.label = old.label
      · have same := signature.unique rule member selected
        subst rule
        obtain ⟨name, newShape⟩ := named_bare_shape plan named shape
        have result : HasType target free bound
            (.collection kind (elements.map (specPattern plan)) rest)
            (.base new.category) :=
          .collectionConstructor (rule := renameUnitReferences old.label new.label new) signature.replaced newShape mapped
        simpa only [specPattern, plan.category_eq] using result
      · simpa only [specPattern, renameUnitReferences, renameUnitInAlgebra] using
          (HasType.collectionConstructor (rule := renameUnitReferences old.label new.label rule)
            (rest := rest) (signature.retained rule member selected) shape mapped)
  termination_by sizeOf pattern

  theorem arguments_typed (signature : Signature source target old new)
      (plan : ReplacementPlan old new) (named : namedArguments? old new = true)
      {free : FreeTypeContext} (bound : List TypeExpr)
      {arguments : List Pattern} {parameters : List TermParam}
      (original : ArgumentsHaveTypes source free bound arguments parameters) :
      ArgumentsHaveTypes target free bound
        (arguments.map (specPattern plan)) parameters := by
    cases original with
    | nil => exact .nil
    | cons represented parameterType argument rest =>
      exact .cons (representation_preserved plan _ _ represented) parameterType
        (typed signature plan named bound argument)
        (arguments_typed signature plan named bound rest)
  termination_by sizeOf arguments

  theorem elements_typed (signature : Signature source target old new)
      (plan : ReplacementPlan old new) (named : namedArguments? old new = true)
      {free : FreeTypeContext} (bound : List TypeExpr)
      {elements : List Pattern} {type : TypeExpr}
      (original : ElementsHaveType source free bound elements type) :
      ElementsHaveType target free bound
        (elements.map (specPattern plan)) type := by
    cases original with
    | nil => exact .nil _ _
    | cons element rest =>
      exact .cons (typed signature plan named bound element)
        (elements_typed signature plan named bound rest)
  termination_by sizeOf elements
end

/-- Declaration keys agree with their term bodies. This is a local source
well-formedness condition, independent of any term-transport conclusion. -/
def TermLabelsCoherent (value : Value) : Prop :=
  ∀ item ∈ value.entries, ∀ rule, item.body = .term rule → item.label = (.term, rule.label)

def checkTermLabelsCoherent (value : Value) : Bool :=
  value.entries.all fun item => match item.body with
    | .term rule => decide (item.label = (.term, rule.label))
    | _ => true

theorem checkTermLabelsCoherent_iff (value : Value) :
    checkTermLabelsCoherent value = true ↔ TermLabelsCoherent value := by
  constructor
  · intro checked item member rule body
    have selected := List.all_eq_true.mp checked item member
    simpa only [body, decide_eq_true_eq] using selected
  · intro coherent
    apply List.all_eq_true.mpr
    intro item member
    cases body : item.body <;> simp only
    case term rule => exact decide_eq_true (coherent item member rule body)

theorem raw_term_member (name : String) (value : Value) (rule : GrammarRule) :
    rule ∈ (flattenRaw name value).terms ↔
      ∃ item ∈ value.entries, item.body = .term rule := by
  simp only [flattenRaw, List.mem_filterMap]
  constructor
  · rintro ⟨item, member, produced⟩
    cases body : item.body <;> try { simp [body] at produced }
    rename_i actual
    have same : actual = rule := by simpa only [body, Option.some.injEq] using produced
    exact ⟨item, member, same ▸ body⟩
  · rintro ⟨item, member, body⟩
    exact ⟨item, member, by rw [body]⟩

/-- The actual successful producer supplies the local signature transport.
The source checks concern declaration labels/origins, not target typing. -/
theorem signature_of_elaborateReplacement (value : Value) (row : Replacement) {result : Value}
    (accepted : elaborateReplacement value row = .ok result)
    (coherent : TermLabelsCoherent value) (valid : ModuleAlgebra.Valid value.entries.toFinset)
    (sourceName targetName : String) :
    ∃ (old : GrammarRule) (_ : ReplacementPlan old row.rule),
      old.label = row.old ∧
      Signature (flattenRaw sourceName value) (flattenRaw targetName result) old row.rule := by
  obtain ⟨item, old, plan, specItems, found, body, oldLabel, _, _, hSpec, hRecheck, _, _⟩ :=
    elaborateReplacement_meets_spec value row accepted
  have member := List.mem_of_find?_eq_some found
  have key : item.label = (.term, row.old) := by simpa using List.find?_some found
  refine ⟨old, plan, oldLabel, ?_⟩
  refine ⟨(raw_term_member _ _ _).mpr ⟨item, member, body⟩, ?_, ?_, ?_⟩
  · intro rule selected sameLabel
    obtain ⟨other, otherMember, otherBody⟩ := (raw_term_member _ _ _).mp selected
    have sameKey : other.label = item.label :=
      (coherent other otherMember rule otherBody).trans
        ((congrArg (fun label => (LabelKind.term, label)) sameLabel).trans (coherent item member old body).symm)
    have sameItem := valid other (List.mem_toFinset.mpr otherMember) item (List.mem_toFinset.mpr member)
      (.inr sameKey)
    have sameBody := congrArg (fun entry : Item => entry.body) sameItem
    rw [otherBody, body] at sameBody
    exact Decl.term.inj sameBody
  · obtain ⟨image, hMem, hSpecItem⟩ := mapM_specItem_mem hSpec member
    simp only [specItem, key, ↓reduceIte, Option.some.injEq] at hSpecItem
    subst hSpecItem
    exact (raw_term_member _ _ _).mpr ⟨_, recheck_retains_member hRecheck hMem, by simp [oldLabel]⟩
  · intro rule selected different
    obtain ⟨other, otherMember, otherBody⟩ := (raw_term_member _ _ _).mp selected
    have retained : other.label ≠ (.term, row.old) := by
      rw [coherent other otherMember rule otherBody]
      intro sameKey
      exact different ((Prod.mk.inj sameKey).2.trans oldLabel.symm)
    obtain ⟨image, imageMember, _, _, imageBody⟩ :=
      elaborateReplacement_retains_unit_transport value row accepted otherMember otherBody retained
    exact (raw_term_member _ _ _).mpr ⟨image, imageMember, by simpa only [oldLabel] using imageBody⟩

/-- Successful named replacement preserves the whole typed pattern in the
actual raw declaration output, not only the selected argument spine. -/
theorem typed_of_elaborateReplacement (value : Value) (row : Replacement) {result : Value}
    (accepted : elaborateReplacement value row = .ok result)
    (coherent : TermLabelsCoherent value) (valid : ModuleAlgebra.Valid value.entries.toFinset)
    (sourceName targetName : String) :
    ∃ (old : GrammarRule) (plan : ReplacementPlan old row.rule),
      old.label = row.old ∧
      ∀ (_ : namedArguments? old row.rule = true) (free : FreeTypeContext) (bound : List TypeExpr)
        (pattern : Pattern) (type : TypeExpr),
        HasType (flattenRaw sourceName value) free bound pattern type →
          HasType (flattenRaw targetName result) free bound (specPattern plan pattern) type := by
  obtain ⟨old, plan, oldLabel, signature⟩ :=
    signature_of_elaborateReplacement value row accepted coherent valid sourceName targetName
  exact ⟨old, plan, oldLabel, fun named free bound pattern type original =>
    typed signature plan named bound original⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransport
