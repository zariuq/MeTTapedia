module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HECoherentTraceNames
public import Mettapedia.Machines.FirstAppearanceOrdinal

/-!
# Run-ordinal HE reports

One ordinal book spans the published trace, not just one answer or one
tick. The report retains value structure, evaluated marks, and the
ordered logical readout environment. It does not serialize an
implementation of the logically equivalent binding constraints.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReports

open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result Frame)
open Mettapedia.Machines.FirstAppearanceOrdinal (Coordinate book encode)
open MachineReports.UpToRenaming (Fixes Presents)

abbrev Presented := Entry.Value × Entry.Value.Environment

def presented (result : Result) : Presented := (result.1, result.2.environment)

inductive RenderedAtom where
  | symbol (name : String)
  | var (name : Coordinate String)
  | grounded (value : GroundedValue)
  | expression (status : Entry.Status) (children : List RenderedAtom)
  deriving Repr

structure Report where
  value : RenderedAtom
  environment : List (Coordinate String × RenderedAtom)
  deriving Repr

mutual
def valueNames : Entry.Value → List String
  | .symbol _ | .grounded _ => []
  | .var name => [name]
  | .expression _ children => childNames children

def childNames : List Entry.Value → List String
  | [] => []
  | first :: rest => valueNames first ++ childNames rest
end

theorem valueNames_rename (rename : Equiv.Perm String) (value : Entry.Value) :
    valueNames (Entry.Value.rename rename value) = (valueNames value).map rename := by
  induction value using Entry.Value.rec (motive_2 := fun children =>
    childNames (children.map (Entry.Value.rename rename)) = (childNames children).map rename) with
  | symbol => simp [valueNames]
  | var => simp [valueNames]
  | grounded => simp [valueNames]
  | expression _ _ children => simpa [valueNames] using children
  | nil => rfl
  | cons _ _ first tail => simp only [List.map_cons, childNames, List.map_append, first, tail]

def renderValue (name : String → Coordinate String) : Entry.Value → RenderedAtom
  | .symbol symbol => .symbol symbol
  | .var key => .var (name key)
  | .grounded value => .grounded value
  | .expression status children => .expression status (children.map (renderValue name))

theorem renderValue_rename (rename : Equiv.Perm String) (before after : String → Coordinate String)
    (names : ∀ x, after (rename x) = before x) (value : Entry.Value) :
    renderValue after (Entry.Value.rename rename value) = renderValue before value := by
  induction value using Entry.Value.rec (motive_2 := fun children =>
    ((children.map (Entry.Value.rename rename)).map (renderValue after)) =
      children.map (renderValue before)) with
  | symbol => simp [renderValue]
  | var => simp [renderValue, names]
  | grounded => simp [renderValue]
  | expression _ _ children => simp [renderValue, children]
  | nil => rfl
  | cons _ _ first tail => simp only [List.map_cons, first, tail]

def environmentNames : Entry.Value.Environment → List String
  | [] => []
  | (name, value) :: rest => name :: (valueNames value ++ environmentNames rest)

theorem environmentNames_rename (rename : Equiv.Perm String) (environment : Entry.Value.Environment) :
    environmentNames (Entry.Value.renameEnvironment rename environment) =
      (environmentNames environment).map rename := by
  induction environment with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨name, value⟩
    simp only [Entry.Value.renameEnvironment_cons, environmentNames, List.map_cons,
      List.map_append, valueNames_rename, ih]

def reportNames (report : Presented) : List String := valueNames report.1 ++ environmentNames report.2

def renameReport (rename : Equiv.Perm String) (report : Presented) : Presented :=
  (Entry.Value.rename rename report.1, Entry.Value.renameEnvironment rename report.2)

theorem reportNames_rename (rename : Equiv.Perm String) (report : Presented) :
    reportNames (renameReport rename report) = (reportNames report).map rename := by
  simp only [reportNames, renameReport, valueNames_rename, environmentNames_rename, List.map_append]

def render (name : String → Coordinate String) (source : Presented) : Report :=
  ⟨renderValue name source.1, source.2.map fun (key, value) => (name key, renderValue name value)⟩

theorem render_rename (rename : Equiv.Perm String) (before after : String → Coordinate String)
    (names : ∀ x, after (rename x) = before x) (report : Presented) :
    render after (renameReport rename report) = render before report := by
  refine congrArg₂ Report.mk (renderValue_rename rename before after names report.1) ?_
  simp only [renameReport, Entry.Value.renameEnvironment, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro row _
  exact Prod.ext (names row.1) (renderValue_rename rename before after names row.2)

def traceNames (trace : Trace Presented) : List String :=
  trace.flatMap (fun tick => tick.flatMap reportNames)

private theorem batchNames_rename (rename : Equiv.Perm String) (batch : List Presented) :
    (batch.map (renameReport rename)).flatMap reportNames = (batch.flatMap reportNames).map rename := by
  induction batch with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.map_cons, List.flatMap_cons, reportNames_rename, List.map_append, ih]

theorem traceNames_rename (rename : Equiv.Perm String) (trace : Trace Presented) :
    traceNames (trace.map (List.map (renameReport rename))) = (traceNames trace).map rename := by
  induction trace with
  | nil => rfl
  | cons first rest ih =>
    simp only [traceNames, List.map_cons, List.flatMap_cons, batchNames_rename, List.map_append] at ih ⊢
    rw [ih]

def presentedTrace (trace : Trace Result) : Trace Presented := trace.map (List.map presented)

def canonicalize (authored : List String) (trace : Trace Presented) : Trace Report :=
  let name := encode authored (book authored (traceNames trace))
  trace.map (List.map (render name))

def canonical (authored : List String) (trace : Trace Result) : Trace Report :=
  canonicalize authored (presentedTrace trace)

theorem canonicalize_rename (authored : List String) (rename : Equiv.Perm String)
    (fixed : Fixes (↑authored.toFinset : Set String) rename) (trace : Trace Presented) :
    canonicalize authored (trace.map (List.map (renameReport rename))) = canonicalize authored trace := by
  have fixesList : ∀ x ∈ authored, rename x = x := fun x seen => fixed x (by simpa using seen)
  let earlier := book authored (traceNames trace)
  unfold canonicalize
  rw [traceNames_rename, Mettapedia.Machines.FirstAppearanceOrdinal.book_map rename fixesList]
  have nameEq := Mettapedia.Machines.FirstAppearanceOrdinal.encode_map rename fixesList earlier
  change (trace.map (List.map (renameReport rename))).map
    (List.map (render (encode authored (earlier.map rename)))) =
      trace.map (List.map (render (encode authored earlier)))
  rw [List.map_map]
  apply List.map_congr_left
  intro tick _
  change (tick.map (renameReport rename)).map (render (encode authored (earlier.map rename))) =
    tick.map (render (encode authored earlier))
  rw [List.map_map]
  apply List.map_congr_left
  intro report _
  exact render_rename rename _ _ nameEq report

private theorem presented_rename (rename : Equiv.Perm String) {a b : Result}
    (related : HECoherentTraceNames.Row rename a b) : presented b = renameReport rename (presented a) :=
  Prod.ext related.1.symm related.2.1.symm

private theorem presented_batch_rename (rename : Equiv.Perm String) {a b : List Result}
    (related : List.Forall₂ (HECoherentTraceNames.Row rename) a b) :
    b.map presented = (a.map presented).map (renameReport rename) := by
  induction related with
  | nil => rfl
  | cons related _ ih => simp only [List.map_cons, presented_rename rename related, ih]

theorem presented_trace_rename (rename : Equiv.Perm String) {a b : Trace Result}
    (coherent : HECoherentTraceNames.Batches rename a b) :
    presentedTrace b = (presentedTrace a).map (List.map (renameReport rename)) := by
  induction coherent with
  | nil => rfl
  | cons batch _ ih =>
    simp only [presentedTrace, List.map_cons] at ih ⊢
    rw [presented_batch_rename rename batch, ih]

/-- The whole published trace has one normal form. Raw constraint records
are not part of the report: the existing source witness relates their
solutions while relating the presented readout structurally. -/
theorem coherent_reports_identical (authored : List String) {a b : Trace Result}
    (coherent : HECoherentTraceNames.Coherent (↑authored.toFinset : Set String) a b) :
    canonical authored a = canonical authored b := by
  obtain ⟨rename, fixed, full⟩ := coherent
  unfold canonical
  rw [presented_trace_rename rename full, canonicalize_rename authored rename fixed]

namespace Examples

open HECoherentTraceNames.Examples (variableResult repeated split)

theorem authored_name_does_not_collide_with_an_ordinal :
    canonical ["0"] [[variableResult "0", variableResult "fresh"], [variableResult "fresh"]] =
      [[⟨.var (.authored "0"), []⟩, ⟨.var (.fresh 0), []⟩], [⟨.var (.fresh 0), []⟩]] := by
  let samples := [[variableResult "0", variableResult "fresh"], [variableResult "fresh"]]
  have collected : traceNames (presentedTrace samples) = ["0", "fresh", "fresh"] := by
    simp [samples, traceNames, presentedTrace, reportNames, presented, variableResult,
      valueNames, environmentNames, Frame.empty]
  have compiled : book ["0"] (traceNames (presentedTrace samples)) = ["fresh"] := by
    rw [collected]
    decide +kernel
  have kept : encode ["0"] ["fresh"] "0" = .authored "0" := by decide +kernel
  have numbered : encode ["0"] ["fresh"] "fresh" = .fresh 0 := by decide +kernel
  change canonical ["0"] samples = _
  unfold canonical canonicalize
  dsimp only
  rw [compiled]
  simp only [samples, presentedTrace, List.map_cons, List.map_nil,
    render, presented, variableResult, renderValue, Frame.empty, kept, numbered]

def separateAnswers (trace : Trace Result) : Trace Report :=
  trace.map fun tick => tick.flatMap fun result => (canonical [] [[result]]).flatten

private theorem names_of_variable_results (names : List (List String)) :
    traceNames (presentedTrace (names.map (List.map variableResult))) = names.flatten := by
  have batchNames (batch : List String) :
      ((batch.map variableResult).map presented).flatMap reportNames = batch := by
    induction batch with
    | nil => rfl
    | cons name tail ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]
      rfl
  induction names with
  | nil => rfl
  | cons batch rest ih =>
    simp only [traceNames, presentedTrace, List.map_cons, List.flatMap_cons, List.flatten_cons] at ih ⊢
    rw [batchNames, ih]

private theorem render_variable_results (authored : List String) (names : List (List String)) :
    canonical authored (names.map (List.map variableResult)) =
      names.map (List.map fun name => ⟨.var (encode authored (book authored names.flatten) name), []⟩) := by
  unfold canonical canonicalize
  rw [names_of_variable_results]
  simp only [presentedTrace, List.map_map, Function.comp_def, render, renderValue, presented,
    variableResult, Frame.empty, List.map_nil]

private theorem lone_name_has_ordinal_zero (name : String) :
    canonical [] [[variableResult name]] = [[⟨.var (.fresh 0), []⟩]] := by
  have one := render_variable_results [] [[name]]
  simpa [Mettapedia.Machines.FirstAppearanceOrdinal.book, Mettapedia.Machines.FirstAppearanceOrdinal.remember,
    encode] using one

theorem numbering_each_answer_loses_the_shared_identity :
    separateAnswers repeated = separateAnswers split ∧ canonical [] repeated ≠ canonical [] split := by
  constructor
  · simp [separateAnswers, repeated, split, lone_name_has_ordinal_zero]
  · have first := render_variable_results [] [["a"], ["a"]]
    have second := render_variable_results [] [["b"], ["c"]]
    have a : encode [] (book [] ["a", "a"]) "a" = .fresh 0 := by decide +kernel
    have b : encode [] (book [] ["b", "c"]) "b" = .fresh 0 := by decide +kernel
    have c : encode [] (book [] ["b", "c"]) "c" = .fresh 1 := by decide +kernel
    have one : canonical [] repeated = [[⟨.var (.fresh 0), []⟩], [⟨.var (.fresh 0), []⟩]] := by
      simpa only [repeated, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.cons_append, List.nil_append, a] using first
    have two : canonical [] split = [[⟨.var (.fresh 0), []⟩], [⟨.var (.fresh 1), []⟩]] := by
      simpa only [split, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.cons_append, List.nil_append, b, c] using second
    intro collapsed
    rw [one, two] at collapsed
    cases collapsed

end Examples

#print axioms coherent_reports_identical
#print axioms Examples.authored_name_does_not_collide_with_an_ordinal
#print axioms Examples.numbering_each_answer_loses_the_shared_identity

end Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReports
