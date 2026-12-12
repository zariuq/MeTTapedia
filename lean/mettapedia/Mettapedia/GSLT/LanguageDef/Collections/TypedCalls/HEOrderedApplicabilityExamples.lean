module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEOrderedApplicability
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEFreshRangeFrame

/-!
# Witnesses for ordered HE applicability

The same declarations distinguish depth-first exploration from grouping
diagnostics by argument position. Both comparisons use the declared types
and the ordinary type-match and renewal judgments.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEOrderedApplicabilityExamples

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Match Spec.Match.Merge
open Spec.Type.RuntimeRefinement Spec.Bindings.ScopeObservation
open HEOrderedApplicability

def arrow : SelectedTypePolicy :=
  ⟨.expression [.symbol "->", .symbol "Number", .symbol "Bool", Atom.atomType],
    [.symbol "Number", .symbol "Bool"], Atom.atomType, rfl⟩

def annotation (subject : String) (type : Atom) : Atom := .expression [.symbol ":", .symbol subject, type]

def space : Space := Space.ofList
  [annotation "f" arrow.functionType, annotation "x" (.symbol "Number"), annotation "x" (.symbol "String"),
    annotation "y" (.symbol "String")]

def expression : Atom := .expression [.symbol "f", .symbol "x", .symbol "y"]

def reads (policy : Policy) : Readings policy := singletonReadings policy (successfulLookup (rawTypeLookupRel space))

theorem operatorTypes : StorageTypesRel space (.symbol "f") [arrow.functionType] :=
  .symbolKnown (.hit (.skip (by intro _; simp [annotation]) (.skip (by intro _; simp [annotation])
    (.skip (by intro _; simp [annotation]) .nil)))) (by simp)

theorem firstTypes : StorageTypesRel space (.symbol "x") [.symbol "Number", .symbol "String"] :=
  .symbolKnown (.skip (by intro _; simp [annotation]) (.hit (.hit
    (.skip (by intro _; simp [annotation]) .nil)))) (by simp)

theorem secondTypes : StorageTypesRel space (.symbol "y") [.symbol "String"] :=
  .symbolKnown (.skip (by intro _; simp [annotation]) (.skip (by intro _; simp [annotation])
    (.skip (by intro _; simp [annotation]) (.hit .nil)))) (by simp)

private theorem number_keeps : TypeMatchRel (.symbol "Number") (.symbol "Number") Bindings.empty Bindings.empty := by
  apply TypeMatchRel.structural (matched := Bindings.empty) (by decide) (by decide) (by decide) (by decide)
  · exact .symSym _ semanticLoopFree_empty
  · exact .mk (by simp [constraints, Bindings.empty]) .nil

private theorem different_symbols {left right : String} (before : Frame) (policy : Policy)
    (notLeftUndefined : left ≠ "%Undefined%") (notLeftAtom : left ≠ "Atom")
    (notRightUndefined : right ≠ "%Undefined%") (notRightAtom : right ≠ "Atom")
    (different : left ≠ right) :
    TypeCheckRel policy (.symbol left) before (.symbol right) (.inl (.symbol right)) := by
  apply TypeCheckRel.rejected
  intro output compared
  have source : TypeMatchRel (.symbol left) (.symbol right) before.bindings output := by
    cases comparison : policy.matching with
    | raw => simpa only [comparison, TypeMatchingPolicy.Rel] using compared
    | finite => exact (show TypeMatchRel (.symbol left) (.symbol right) before.bindings output ∧
          ∃ valuation, RuntimeRefinement.TypeBindingSatisfied valuation output from by
            simpa only [comparison, TypeMatchingPolicy.Rel] using compared).1
  obtain ⟨_, matchProof, _⟩ := source.structural_of_nonWildcard
    (by simpa [Atom.undefinedType] using notLeftUndefined) (by simpa [Atom.atomType] using notLeftAtom)
    (by simpa [Atom.undefinedType] using notRightUndefined) (by simpa [Atom.atomType] using notRightAtom)
  cases matchProof with
  | symSym => exact different rfl

private theorem number_check (policy : Policy) :
    TypeCheckRel policy (.symbol "Number") Frame.empty (.symbol "Number") (.inr Frame.empty) :=
  .accepted (.unchanged (Frame.empty.preserved_type_match policy number_keeps))

private theorem first_fails (policy : Policy) :
    TypeCheckRel policy (.symbol "Number") Frame.empty (.symbol "String") (.inl (.symbol "String")) :=
  different_symbols _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem second_fails (policy : Policy) :
    TypeCheckRel policy (.symbol "Bool") Frame.empty (.symbol "String") (.inl (.symbol "String")) :=
  different_symbols _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem symbol_not_kind (subject formal : String) (notAtom : formal ≠ "Atom") (notSymbol : formal ≠ "Symbol") :
    ∀ kind, MetaTypeRel (.symbol subject) kind → ¬ArgumentKindCut (.symbol formal) kind := by
  intro _ kind
  cases kind
  exact ArgumentKindCut.not_of_ne (by simpa [Atom.atomType] using notAtom) (by simpa [Atom.symbolType] using notSymbol)

def errorAtFirst : Atom := mkError expression (.badArgType 1 (.symbol "Number") (.symbol "String"))
def errorAtSecond : Atom := mkError expression (.badArgType 2 (.symbol "Bool") (.symbol "String"))

theorem ordered_application (policy : Policy) :
    Application (reads policy) expression Atom.undefinedType arrow Frame.empty
      [.inl (errorAtSecond, Frame.empty), .inl (errorAtFirst, Frame.empty)] := by
  have first : Operand (reads policy) expression (.symbol "x") (.symbol "Number") 1 Frame.empty
      [.inr Frame.empty, .inl (errorAtFirst, Frame.empty)] := by
    refine .checked (symbol_not_kind _ _ (by decide) (by decide)) ⟨_, firstTypes, rfl⟩ ?_
    have candidates := CandidateChecks.typeAccepted (reads := reads policy) (expression := expression)
      (position := 1) (formal := .symbol "Number") (actual := .symbol "Number")
      (first := Frame.empty) (frames := []) ⟨_, number_check policy, rfl⟩
      (.typeRejected (actual := .symbol "String") ⟨_, first_fails policy, rfl⟩ .nil)
    simpa [errorAtFirst, argumentFailure, Entry.Value.ofAtom, Entry.Value.erase] using candidates
  have second : Operand (reads policy) expression (.symbol "y") (.symbol "Bool") 2 Frame.empty
      [.inl (errorAtSecond, Frame.empty)] := by
    refine .checked (symbol_not_kind _ _ (by decide) (by decide)) ⟨_, secondTypes, rfl⟩ ?_
    have candidates := CandidateChecks.typeRejected (reads := reads policy) (expression := expression)
      (position := 2) (formal := .symbol "Bool") (actual := .symbol "String")
      ⟨_, second_fails policy, rfl⟩ .nil
    simpa [errorAtSecond, argumentFailure, Entry.Value.ofAtom, Entry.Value.erase] using candidates
  exact .check (operator := .symbol "f") (arguments := [.symbol "x", .symbol "y"]) rfl rfl
    (.argument first (.reached (.argument second (.failure .nil)) (.failure .nil)))

theorem exact_order_at_the_expression_boundary (policy : Policy) :
    Plan (reads policy) expression (.symbol "f") Atom.undefinedType Frame.empty
      [.diagnostic errorAtSecond Frame.empty, .diagnostic errorAtFirst Frame.empty] := by
  have scan : Scan (reads policy) expression Atom.undefinedType Frame.empty [.type arrow.functionType]
      (.exhausted [(errorAtSecond, Frame.empty), (errorAtFirst, Frame.empty)]) :=
    .rejected (ordered_application policy) rfl .nil
  have reply : (reads policy).infer Frame.empty.bindings (.symbol "f") Atom.undefinedType
      [.type arrow.functionType] := ⟨_, operatorTypes, rfl⟩
  exact .exhausted reply rfl scan

theorem grouping_by_position_is_observably_different (policy : Policy) :
    AdmissionApplicationRel KindArgumentAdmissionRel space (rawTypeLookupRel space) policy expression
      Atom.undefinedType arrow Frame.empty [] [errorAtFirst, errorAtSecond] ∧
    [errorAtFirst, errorAtSecond] ≠ [errorAtSecond, errorAtFirst] := by
  have first : KindArgumentAdmissionRel space (rawTypeLookupRel space) policy expression (.symbol "x")
      (.symbol "Number") 1 Frame.empty [Frame.empty] [errorAtFirst] := by
    refine .inferred (symbol_not_kind _ _ (by decide) (by decide)) ?_
    exact .cons firstTypes (.cons (number_check policy) (.cons (first_fails policy) .nil)) .nil
  have second : KindArgumentAdmissionRel space (rawTypeLookupRel space) policy expression (.symbol "y")
      (.symbol "Bool") 2 Frame.empty [] [errorAtSecond] := by
    refine .inferred (symbol_not_kind _ _ (by decide) (by decide)) ?_
    exact .cons secondTypes (.cons (second_fails policy) .nil) .nil
  refine ⟨?_, by decide +kernel⟩
  have arguments : AdmissionArgumentsRel KindArgumentAdmissionRel space (rawTypeLookupRel space) policy
      expression 1 [.symbol "x", .symbol "y"] arrow.argumentTypes [Frame.empty] [] [errorAtFirst, errorAtSecond] :=
    .cons (AdmissionFramesRel.single first) (.cons (AdmissionFramesRel.single second) .nil)
  exact .checked (operator := .symbol "f") (arguments := [.symbol "x", .symbol "y"]) rfl arguments .nil

def specializedParameterError : Atom := mkError expression (.badArgType 2 (.symbol "Number") (.symbol "String"))

theorem a_refined_parameter_is_reported_in_its_reached_frame :
    ∃ reached : Frame,
      Frame.TypeRenewRel Policy.finiteTypes (.var "t") (.symbol "Number") Frame.empty reached ∧
      CandidateChecks (reads Policy.finiteTypes) expression (.var "t") 2 reached [.type (.symbol "String")]
        [.inl (specializedParameterError, reached)] := by
  obtain ⟨reached, assigned, renewed, read⟩ := HEFreshRangeFrame.declared_range_frame
    Policy.finiteTypes Frame.empty "t" (.symbol "Number") rfl (by decide) (by decide)
    (by simp [Frame.empty, specBindingVars, Bindings.empty])
  have rejected : TypeCheckRel Policy.finiteTypes (.var "t") reached (.symbol "String") (.inl (.symbol "String")) := by
    apply TypeCheckRel.rejected
    rintro _ ⟨matched, valuation, sound⟩
    obtain ⟨_, localMatch, merged⟩ := matched.structural_of_nonWildcard (by decide) (by decide) (by decide) (by decide)
    cases localMatch with
    | varNonVar _ _ =>
      obtain ⟨before, after⟩ := ((merged.logicalMerge ⟨valuation, sound⟩).solutions valuation).mp sound
      have oldValue : valuation "t" = .symbol "Number" := by
        simpa only [applyTypeValuation] using before.1 "t" (.symbol "Number")
          (by simp [assigned, HEFreshRangeFrame.extend])
      have newValue : valuation "t" = .symbol "String" := by
        simpa only [applyTypeValuation] using after.1 "t" (.symbol "String")
          (by simp [Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup])
      exact (by decide : Atom.symbol "Number" ≠ .symbol "String") (oldValue.symm.trans newValue)
  refine ⟨reached, renewed, ?_⟩
  have traced := CandidateChecks.typeRejected (reads := reads Policy.finiteTypes) (expression := expression)
    (position := 2) (formal := .var "t") (actual := .symbol "String") ⟨_, rejected, rfl⟩ .nil
  simpa [specializedParameterError, argumentFailure, Entry.Value.ofAtom, read Policy.finiteTypes] using traced

def limitError : Atom := Atom.error (.symbol "y") (.expression [.symbol "TypeSearchLimit", .grounded (.int 4)])

theorem exhausted_scan_prioritizes_limits_without_deduplicating :
    preferredDiagnostics [(errorAtSecond, Frame.empty), (limitError, Frame.empty), (limitError, Frame.empty)] =
      [(limitError, Frame.empty), (limitError, Frame.empty)] := by
  simp [preferredDiagnostics, isTypeSearchLimit, limitError, Atom.error, errorAtSecond, mkError, ErrorCode.toAtom]

#print axioms ordered_application
#print axioms exact_order_at_the_expression_boundary
#print axioms grouping_by_position_is_observably_different
#print axioms a_refined_parameter_is_reported_in_its_reached_frame
#print axioms exhausted_scan_prioritizes_limits_without_deduplicating

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEOrderedApplicabilityExamples
