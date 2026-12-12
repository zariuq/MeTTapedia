module

public import Mettapedia.Languages.ProcessCalculi.MORK.WorkQueueExec

/-! Quoting compatibility-mode directives with ordered additions and removals. -/


@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.MORK.SourceExecQuote

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-- A sink in the add/remove fragment of the explicit output syntax. -/
inductive Update where
  | add (atom : Atom)
  | remove (atom : Atom)

def Update.toSink : Update → Sink
  | .add atom => .add atom
  | .remove atom => .remove atom

def Update.quote : Update → Atom
  | .add atom => .expression [.symbol "+", atom]
  | .remove atom => .expression [.symbol "-", atom]

def output (updates : List Update) : Atom :=
  .expression (.symbol "O" :: updates.map Update.quote)

theorem parseSinkList_quote (updates : List Update) :
    parseSupportedSinkList (updates.map Update.quote) = some (updates.map Update.toSink) := by
  induction updates with
  | nil => rfl
  | cons update rest ih =>
      cases update <;>
        simp [Update.quote, Update.toSink, parseSupportedSinkList, parseSupportedSink, ih]

theorem parseTemplate_output (updates : List Update) :
    parseSupportedTemplate (output updates) = some (mkTemplate (updates.map Update.toSink)) := by
  simp [output, parseSupportedTemplate, parseSinkList_quote]

theorem output_injective : Function.Injective output := by
  have sinkInjective : Function.Injective Update.toSink := by
    intro left right equal
    cases left <;> cases right <;> cases equal <;> rfl
  intro left right equal
  have parsed := congrArg parseSupportedTemplate equal
  simp only [parseTemplate_output, Option.some.injEq] at parsed
  exact (List.map_injective_iff.mpr sinkInjective) (congrArg Template.sinks parsed)

/-- Keep the authored location term, including its exact spelling. -/
def encode (location : Atom) (patterns : List Atom) (updates : List Update) : Atom :=
  .expression [.symbol "exec", location, .expression (.symbol "," :: patterns), output updates]

/-- A datum with a different head cannot be the quoted directive. -/
@[simp] theorem encode_ne_of_head (location : Atom) (patterns : List Atom) (updates : List Update)
    (head : String) (fields : List Atom) (different : "exec" ≠ head) :
    encode location patterns updates ≠ .expression (.symbol head :: fields) := by
  simp [encode, different]

@[simp] theorem ne_encode_of_head (location : Atom) (patterns : List Atom) (updates : List Update)
    (head : String) (fields : List Atom) (different : "exec" ≠ head) :
    .expression (.symbol head :: fields) ≠ encode location patterns updates :=
  (encode_ne_of_head location patterns updates head fields different).symm

/-- Extending the body of an empty directive keeps its decoded scheduling
fields and supplies the exact input patterns and ordered output actions. -/
theorem extract_encode (location : Atom) (patterns : List Atom) (updates : List Update) :
    extractSupportedSourceExecFact (encode location patterns updates) =
      (extractSupportedSourceExecFact (encode location [] [])).map fun empty =>
        { empty with atom := encode location patterns updates
                     rule := { empty.rule with input := .compat (mkPattern patterns)
                                               tmpl := mkTemplate (updates.map Update.toSink) } } := by
  simp [encode, extractSupportedSourceExecFact, extractRawExecFact, decodeSupportedSourceExec,
    parseSupportedInput, parseTemplate_output]

example (atom : Atom) : output [.add atom, .remove atom] ≠ output [.remove atom, .add atom] := by
  intro equal
  have orders := output_injective equal
  cases orders

end Mettapedia.Languages.ProcessCalculi.MORK.SourceExecQuote
