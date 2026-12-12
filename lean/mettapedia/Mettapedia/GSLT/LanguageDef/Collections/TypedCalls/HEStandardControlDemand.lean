module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEFixedRangeDemand
public import Mettapedia.Languages.MeTTa.HE.CollectionStdlibSource

/-!
# Closed demands at the standard HE control calls

This is the interface of the authored and registered controls, with the
grounded operations represented at their usual symbolic lookup ports. The
control bodies continue to run the existing world judgments: the theorem
does not replace space matching, sequencing, or collection with an oracle.
The operator-read condition rules out a shadowed or overloaded port.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEStandardControlDemand

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type Spec.Type.Presentation
open HEWorldCallBoundary HEFixedRangeDemand
open HEWorldCallModes (Enters kept_exact)
open CollectionStdlibSource (app arrow declaration)

inductive Control where
  | letExpr | caseExpr | superpose | collapse | unify | matchSpace | chain

def Control.name : Control → String
  | .letExpr => "let"
  | .caseExpr => "case"
  | .superpose => "superpose"
  | .collapse => "collapse"
  | .unify => "unify"
  | .matchSpace => "match"
  | .chain => "chain"

def Control.parameters : Control → List Atom
  | .letExpr => [Atom.atomType, Atom.undefinedType, Atom.atomType]
  | .caseExpr => [Atom.atomType, Atom.expressionType]
  | .superpose => [Atom.expressionType]
  | .collapse => [Atom.atomType]
  | .unify => [Atom.atomType, Atom.atomType, Atom.atomType, Atom.atomType]
  | .matchSpace => [.symbol "SpaceType", Atom.atomType, Atom.atomType]
  | .chain => [Atom.atomType, Atom.variableType, Atom.atomType]

def Control.range : Control → Atom
  | .collapse => Atom.atomType
  | _ => Atom.undefinedType

def Control.signature (control : Control) : SelectedTypePolicy :=
  ⟨arrow control.parameters control.range, control.parameters, control.range, rfl⟩

theorem Control.wildcard (control : Control) : WildcardRange control.signature.returnType := by
  cases control <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem Control.return_demand (control : Control) : invocationReturnType control.signature = control.range := by
  cases control <;> rfl

theorem let_declaration_is_authored : Control.letExpr.signature.functionType = CollectionStdlibSource.letType := rfl
theorem collapse_declaration_is_authored : Control.collapse.signature.functionType = CollectionStdlibSource.collapseType := rfl
theorem unify_declaration_is_registered : Control.unify.signature.functionType = CollectionStdlibSource.unifyType := rfl
theorem chain_declaration_is_registered :
    declaration Control.chain.name Control.chain.signature.functionType ∈ CollectionStdlibSource.instructionTypeRows := by
  decide +kernel

/-- The whole ordered control run (with any choices and world effects in
its actual body) transports at a closed demand when that demand enters the
expression. `collapse` still returns at `Atom`; the other six still return
at `%Undefined%`. An overload is not covered by this sole-port theorem. -/
theorem Control.transfer_closed_run {Context World : Type} (control : Control)
    (env : WorldEnvironment Context World) (label : Context) (policy : Policy) (site : CallSite) (value : Entry.Value)
    (later : Atom) (before after : World) (reports : List Result)
    (firstClosed : TypeSubst.typeVars site.expected = []) (laterClosed : TypeSubst.typeVars later = [])
    (operator : site.operator.erase = .symbol control.name)
    (soleRead : ∀ types, env.lookup site.typeScope (env.view before label) site.caller.bindings
      (.symbol control.name) Atom.undefinedType types → types = [control.signature.functionType])
    (entry : Enters policy site.caller value later .interpret)
    (source : ExpressionRun env label policy site value before reports after) :
    ExpressionRun env label policy { site with expected := later } value before reports after :=
  complete_fixed_range env label policy site value later before after reports control.signature control.wildcard
    firstClosed laterClosed (fun types read => soleRead types (operator ▸ read)) entry source

theorem held_atom_is_not_a_control_entry (policy : Policy) (frame : Frame) (value : Entry.Value) :
    ¬Enters policy frame value Atom.atomType .interpret := by
  intro entered
  have delivered := Entry.atom_demand policy.reentry (frame.read policy value).status (frame.read policy value).erase
  cases Entry.functional entered delivered

theorem held_expression_is_not_a_control_entry (policy : Policy) (frame : Frame) (value : Entry.Value)
    (status : Entry.Status) (fields : List Entry.Value)
    (shape : frame.read policy value = .expression status fields) :
    ¬Enters policy frame value Atom.expressionType .interpret := by
  intro entered
  unfold Enters at entered
  rw [shape, Entry.Value.erase, Entry.Value.status] at entered
  generalize fields.map Entry.Value.erase = atoms at entered
  cases entered with
  | expression _ blocked _ => exact blocked (Or.inr (Or.inl rfl))

namespace Probes

def numeral (n : Int) : Atom := .grounded (.int n)
def binder : Atom := .var "n"
def consequence : Atom := app "Result" [binder]
def alternatives : Atom := .expression [.expression [binder, consequence]]
def spaceHandle : Atom := .grounded (.custom "SpaceType" "facts")

def sampleOperands : Control → List Atom
  | .letExpr => [binder, numeral 7, consequence]
  | .caseExpr => [numeral 7, alternatives]
  | .superpose => [.expression [numeral 3, numeral 3, numeral 5]]
  | .collapse => [app "superpose" [.expression [numeral 3, numeral 3, numeral 5]]]
  | .unify => [numeral 7, binder, consequence, Atom.empty]
  | .matchSpace => [spaceHandle, app "Fact" [binder], consequence]
  | .chain => [app "eval" [numeral 7], binder, consequence]

def table (control : Control) : Space :=
  .ofList [declaration control.name control.signature.functionType]

def site (control : Control) (demand : Atom) : CallSite :=
  ⟨[], [], .symbol control.name, (sampleOperands control).map Entry.Value.ofAtom, demand, Frame.empty⟩

def environment (minimal : Minimal.Services) (dispatch : Spec.Eval.GroundedDispatch) : WorldEnvironment Space Unit :=
  { WorldEnvironment.readOnly minimal dispatch rawLookup with arguments := kindArgumentService }

theorem exact_operator_table (control : Control) :
    StorageTypesRel (table control) (.symbol control.name) [control.signature.functionType] := by
  exact .symbolKnown (.hit .nil) (by simp)

private theorem scalar_admission (space : Space) (policy : Policy) (expression formal inferred : Atom)
    (value : Mettapedia.Languages.MeTTa.OSLFCore.GroundedValue) (position : Nat)
    (notAtom : formal ≠ Atom.atomType) (notKind : formal ≠ Atom.groundedType)
    (query : StorageTypesRel space (.grounded value) [inferred])
    (keeps : TypeMatchRel formal inferred Frame.empty.bindings Frame.empty.bindings) :
    KindArgumentAdmissionRel space (rawTypeLookupRel space) policy expression (.grounded value) formal position
      Frame.empty [Frame.empty] [] := by
  apply KindArgumentAdmissionRel.inferred
  · intro _ kind
    cases kind
    exact ArgumentKindCut.not_of_ne notAtom notKind
  · have accepted : TypeCheckRel policy formal Frame.empty inferred (.inr Frame.empty) :=
      .accepted (.unchanged (Frame.empty.preserved_type_match policy keeps))
    exact .cons query (.cons accepted .nil) .nil

private theorem space_type_matches : TypeMatchRel (.symbol "SpaceType") (.symbol "SpaceType")
    Frame.empty.bindings Frame.empty.bindings := by
  open Spec.Match Spec.Match.Merge in
  apply TypeMatchRel.structural (matched := Bindings.empty) (by decide) (by decide) (by decide) (by decide)
  · exact .symSym _ semanticLoopFree_empty
  · apply MergeRel.mk (order := [])
    · simp [constraints, Bindings.empty]
    · exact .nil

/-- Each sample reaches the applicability gate through its actual operand
roles. In particular the literal Number in `let` and the grounded space
in `match` really consult their type ports. -/
theorem sample_admitted (control : Control) (policy : Policy) (expression : Atom) :
    AdmissionArgumentsRel KindArgumentAdmissionRel (table control) (rawTypeLookupRel (table control)) policy expression
      1 (sampleOperands control) control.signature.argumentTypes [Frame.empty] [Frame.empty] [] := by
  have held (space : Space) (atom : Atom) (position : Nat) :
      AdmissionFramesRel KindArgumentAdmissionRel space (rawTypeLookupRel space) policy expression atom
        Atom.atomType position [Frame.empty] [Frame.empty] [] :=
    AdmissionFramesRel.single (.held _ _ _ _ _ _ _)
  have expressionKind (space : Space) (children : List Atom) (position : Nat) :
      AdmissionFramesRel KindArgumentAdmissionRel space (rawTypeLookupRel space) policy expression (.expression children)
        Atom.expressionType position [Frame.empty] [Frame.empty] [] :=
    AdmissionFramesRel.single (.kind (.expression children) .expression)
  cases control with
  | letExpr =>
    have scalar := AdmissionFramesRel.single (scalar_admission (table .letExpr) policy expression
      Atom.undefinedType (.symbol "Number") (.int 7) 2
      (by decide) (by decide) (.groundedKnown (.int 7) (by decide)) (.undefinedLeft _ _))
    exact .cons (held _ _ _) (.cons scalar (.cons (held _ _ _) .nil))
  | caseExpr => exact .cons (held _ _ _) (.cons (expressionKind _ _ _) .nil)
  | superpose => exact .cons (expressionKind _ _ _) .nil
  | collapse => exact .cons (held _ _ _) .nil
  | unify => exact .cons (held _ _ _) (.cons (held _ _ _) (.cons (held _ _ _) (.cons (held _ _ _) .nil)))
  | matchSpace =>
    have scalar := AdmissionFramesRel.single (scalar_admission (table .matchSpace) policy expression
      (.symbol "SpaceType") (.symbol "SpaceType") (.custom "SpaceType" "facts") 1
      (by decide) (by decide) (.groundedKnown (.custom _ _) (by decide)) space_type_matches)
    exact .cons scalar (.cons (held _ _ _) (.cons (held _ _ _) .nil))
  | chain =>
    exact .cons (held _ _ _)
      (.cons (AdmissionFramesRel.single (.kind (.variable "n") .variable)) (.cons (held _ _ _) .nil))

theorem site_expression (control : Control) (demand : Atom) :
    (site control demand).expression = app control.name (sampleOperands control) := by
  simp [CallSite.expression, site, app, Entry.Value.erase, List.map_map, Function.comp_def,
    Entry.Value.erase_ofAtom]

theorem sample_selected (minimal : Minimal.Services) (dispatch : Spec.Eval.GroundedDispatch)
    (control : Control) (policy : Policy) (demand : Atom) :
    CapturedPlan (environment minimal dispatch) (table control) () policy (site control demand)
      [control.signature.functionType] (.selected control.signature [Frame.empty]) := by
  have arguments := sample_admitted control policy (app control.name (sampleOperands control))
  have returned := control.wildcard.retain demand policy Frame.empty
  have appCheck : AdmissionApplicationRel KindArgumentAdmissionRel (table control) (rawTypeLookupRel (table control)) policy
      (app control.name (sampleOperands control)) demand control.signature Frame.empty [Frame.empty] [] :=
    .checked rfl arguments (.cons returned .nil)
  have scan := AdmissionScanRel.selected (candidates := []) appCheck (by simp)
  refine ⟨?_, ?_⟩
  · simpa [environment, WorldEnvironment.readOnly, site, Entry.Value.erase, rawLookup, rawTypeLookupRel]
      using exact_operator_table control
  · change AdmissionScanRel KindArgumentAdmissionRel (table control) (rawTypeLookupRel (table control)) policy
      (site control demand).expression demand Frame.empty [control.signature.functionType] (.selected control.signature [Frame.empty])
    rw [site_expression]
    exact scan

#print axioms sample_admitted
#print axioms sample_selected

end Probes

#print axioms Control.transfer_closed_run
#print axioms held_atom_is_not_a_control_entry
#print axioms held_expression_is_not_a_control_entry

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEStandardControlDemand
