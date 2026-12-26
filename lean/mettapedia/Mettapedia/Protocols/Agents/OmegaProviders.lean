module

public import Mathlib.Tactic

/-!
# Omega's provider answers: validation and the commands the loop runs

A model of `_validate_response` and `llmResponseToSExpr` in upstream Omega's
`src/providers.py` (88c84bee21).  A provider answers a list of tool calls or
an error.  Validation gives each call not already failed the first failure
among: no tool of that name, a parameter missing, a parameter not text.  The
rendering is the list the loop parses into commands: one entry per call,
carrying the call's id.

Proved here:
* validation keeps the calls, their ids and their order;
* a validated call is good exactly when it did not fail before, names a tool
  of the request, and carries every parameter of that tool as text;
* the commands of an answer that is not an error carry exactly its calls' ids,
  in order: the contract `OmegaLoop.tool_calls_answered` assumes;
* an answer with no calls is an error unless it reached the output limit.

Boundaries: names, ids and texts are strings and argument values are text or
not; the S-expression's characters, its escaping and the JSON of a failed
call's arguments are outside the model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Protocols.Agents.OmegaProviders

/-- An argument value: text, or anything else (a number, a list, ...). -/
inductive Value where
  | text : String → Value
  | other : Value
  deriving DecidableEq

/-- A tool: its name and its parameters' names, in order. -/
structure Tool where
  name : String
  params : List String

/-- A tool call as a provider answers it. -/
structure Call where
  id : String
  name : String
  args : List (String × Value)
  error : Option String

/-- An answer: its calls, its error, and whether it reached the output limit. -/
structure Answer where
  calls : List Call
  error : Option String
  limitReached : Bool

/-- The tool a call names: the request's tools are a dict built in order, so a
name given twice is the later tool. -/
def findTool (tools : List Tool) (name : String) : Option Tool :=
  (tools.filter (fun t => t.name = name)).getLast?

/-- The value of a parameter: the first argument of that name. -/
def argOf (args : List (String × Value)) (p : String) : Option Value :=
  (args.find? (fun a => a.1 = p)).map Prod.snd

/-- The first failing parameter check, in the tool's parameter order. -/
def paramFailure (args : List (String × Value)) : List String → Option String
  | [] => none
  | p :: ps =>
    match argOf args p with
    | none => some ("not set: " ++ p)
    | some (Value.text _) => paramFailure args ps
    | some Value.other => some ("not a string: " ++ p)

/-- One call checked against the request's tools. -/
def checkCall (tools : List Tool) (c : Call) : Call :=
  match c.error with
  | some _ => c
  | none =>
    match findTool tools c.name with
    | none => { c with error := some ("Unknown tool: " ++ c.name) }
    | some t => { c with error := paramFailure c.args t.params }

/-- `_validate_response`. -/
def validate (tools : List Tool) (a : Answer) : Answer :=
  if a.calls = [] ∧ a.error = none ∧ a.limitReached = false then
    { a with error := some "List of tool calls is empty" }
  else
    { a with calls := a.calls.map (checkCall tools) }

/-- What the loop parses from `llmResponseToSExpr`: an error, or one entry per
call with the call's id and its command. -/
inductive Commands where
  | failed : String → Commands
  | entries : List (String × Call) → Commands

def render (a : Answer) : Commands :=
  match a.error with
  | some e => Commands.failed e
  | none => Commands.entries (a.calls.map (fun c => (c.id, c)))

/-- Checking a call keeps its id. -/
@[simp] theorem checkCall_id (tools : List Tool) (c : Call) : (checkCall tools c).id = c.id := by
  unfold checkCall
  split
  · rfl
  · split <;> rfl

/-- Validation keeps the calls' ids, in order, whenever it keeps the calls. -/
theorem validate_ids (tools : List Tool) (a : Answer)
    (h : ¬ (a.calls = [] ∧ a.error = none ∧ a.limitReached = false)) :
    (validate tools a).calls.map Call.id = a.calls.map Call.id := by
  unfold validate
  rw [ite_eq_right h]
  simp [List.map_map, Function.comp_def]

/-- The first failure among the parameters is none exactly when every
parameter has a text argument. -/
theorem paramFailure_eq_none_iff (args : List (String × Value)) (ps : List String) :
    paramFailure args ps = none ↔ ∀ p ∈ ps, ∃ s, argOf args p = some (Value.text s) := by
  induction ps with
  | nil => simp [paramFailure]
  | cons p ps ih =>
    simp only [paramFailure, List.mem_cons, forall_eq_or_imp]
    cases h : argOf args p with
    | none => simp
    | some v =>
      cases v with
      | text s => simp [ih]
      | other => simp

/-- A validated call is good exactly when it did not fail before, names a tool
of the request, and carries every parameter of that tool as text. -/
theorem checkCall_good_iff (tools : List Tool) (c : Call) :
    (checkCall tools c).error = none ↔
      c.error = none ∧ ∃ t, findTool tools c.name = some t ∧
        ∀ p ∈ t.params, ∃ s, argOf c.args p = some (Value.text s) := by
  unfold checkCall
  cases hc : c.error with
  | some e => simp [hc]
  | none =>
    cases findTool tools c.name with
    | none => simp
    | some t => simp [paramFailure_eq_none_iff]

/-- **The commands carry the calls' ids, in order.**  For an answer that is
not an error after validation, the commands parsed from its rendering list
exactly the ids of its calls; the loop's tool messages answer those calls. -/
theorem commands_ids (tools : List Tool) (a : Answer)
    (hok : (validate tools a).error = none) :
    render (validate tools a) =
      Commands.entries ((validate tools a).calls.map (fun c => (c.id, c))) ∧
    ((validate tools a).calls.map (fun c => (c.id, c))).map Prod.fst = a.calls.map Call.id := by
  refine ⟨by simp [render, hok], ?_⟩
  have h : ¬ (a.calls = [] ∧ a.error = none ∧ a.limitReached = false) := by
    intro hempty
    simp [validate, hempty] at hok
  rw [List.map_map]
  simpa [Function.comp_def] using validate_ids tools a h

/-- **An answer with no calls is an error unless it reached the limit.** -/
theorem empty_answer (tools : List Tool) (a : Answer) (hcalls : a.calls = [])
    (herr : a.error = none) :
    (validate tools a).error = none ↔ a.limitReached = true := by
  cases hl : a.limitReached
  · simp [validate, hcalls, herr, hl]
  · simp [validate, hcalls, herr, hl]

end Mettapedia.Protocols.Agents.OmegaProviders
