module

public import Mettapedia.GSLT.Parsing.ScopedGrammarOpenings
public import Mettapedia.Languages.Lean.ParserRegistrationCompiler

/-!
# Opening a namespace in an ordered parser table

Activating a library contributes an entire ordered block at the point
of activation. Compile the resulting rule list or update the table as
each declaration appears. Every row, diagnostic and token agrees.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ParserRegistrationCompiler.Openings

open ParserDescription ParserDescriptorLowering
open Mettapedia.GSLT.Parsing
open ScopedGrammarOpenings

def action : Effect → Action Name Registration
  | .push => .push
  | .pop => .pop
  | .delimit k => .delimit k
  | .localRule r => .locally r
  | .registration e => .publish e
  | .activate b n => .openScope b n

def note (s : Log Name Registration) (e : Effect) : Log Name Registration :=
  applyAction record Mark.one s (action e)

def initialState (base : List Registration) (lib : Library Name Registration) : SourceState :=
  { ScopedGrammarState.initial base with registry := lib }

theorem single (lib : Library Name Registration) (base : List Registration)
    (s : Log Name Registration) (e : Effect) :
    view lib sourceAdd base (note s e) = sourceEffect e (view lib sourceAdd base s) := by
  rw [note, step]
  cases e with
  | registration u => cases u <;> rfl
  | _ => rfl

theorem materialize (lib : Library Name Registration) (base : List Registration)
    (xs : List Effect) (s : Log Name Registration) :
    view lib sourceAdd base (xs.foldl note s) =
      xs.foldl (fun u e => sourceEffect e u) (view lib sourceAdd base s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => rw [List.foldl_cons, List.foldl_cons, ih, single]

/-- At every precedence, the order in each compiled table includes
ties and unsuccessful descriptor translations. -/
theorem compiled (bindings : Bindings) (lib : Library Name Registration)
    (base : List Registration) (xs : List Effect) :
    compileState bindings (view lib sourceAdd base (xs.foldl note (start lib))) =
      xs.foldl (fun u e => targetEffect bindings e u)
        (compileState bindings (initialState base lib)) := by
  rw [materialize, at_start, effects_commute]
  rfl

/-! Two scopes contain competing rules of identical priority. Changing
the order of the openings reverses their order at the same table key. -/
namespace Controls

def word (s : String) : Name := .str .anonymous s
def rule (s : String) : Registration :=
  ⟨word "term", word s, 1000, .node (word s) 1024 (.symbol "shared")⟩
def lib (n : Name) : Option (List Registration) :=
  if n = word "X" then some [rule "x", rule "x2"]
  else if n = word "Y" then some [rule "y"] else none

def choices (xs : List Effect) : List Name :=
  let env := view lib sourceAdd [rule "base"] (xs.foldl note (start lib))
  match env.frames with
  | [] => []
  | f :: _ => f.value.reverse.map (·.declaration)

def xy : List Effect :=
  [.push, .localRule (rule "l"), .activate true (word "X"), .activate true (word "Y")]
def yx : List Effect :=
  [.push, .localRule (rule "l"), .activate true (word "Y"), .activate true (word "X")]

theorem tied :
    choices xy = ["y", "x2", "x", "l", "base"].map word ∧
    choices yx = ["x2", "x", "y", "l", "base"].map word ∧
    choices xy ≠ choices yx := by
  decide +kernel

theorem restoration :
    choices (xy ++ [.activate true (word "X")]) = choices xy ∧
    choices (xy ++ [.pop]) = [word "base"] ∧
    choices (xy ++ [.registration (.global (rule "g")), .pop]) = [word "g", word "base"] := by
  decide +kernel

theorem late_registration :
    choices (xy ++ [.registration (.scoped (word "X") (rule "late"))]) =
      word "late" :: choices xy ∧
    choices (xy ++ [.registration (.scoped (word "X") (rule "late")), .pop,
        .activate true (word "X")]) = ["late", "x2", "x", "base"].map word := by
  decide +kernel

end Controls

end Mettapedia.Languages.Lean.ParserRegistrationCompiler.Openings
