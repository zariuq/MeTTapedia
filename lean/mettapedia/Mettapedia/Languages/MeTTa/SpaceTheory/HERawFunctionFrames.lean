import Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry

/-!
# Function and chain frames on a raw activation

Installation descends into the child of a chain before the first atom is
exposed to the call's scope. The chain frame keeps the template untouched.
When a child returns, its own scope exit precedes the binder substitution.
The installed continuation inherits the departing chain's visible names.
The function delimiter then unwraps `return`, resumes embedded work, or
produces the source NoReturn diagnostic; these are not type-cast decisions.
-/

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value)
open Spec.Eval.Minimal (embeddedInstruction functionTerminalResult)

structure Chain where
  binder : String
  template : Value
  scope : List String

inductive Finish where
  | functionResult
  | operandResult

structure Cursor where
  atom : Value
  outside : List String
  chains : List Chain
  finish : Finish := .functionResult

def Cursor.asOperand (current : Cursor) : Cursor := {current with finish := .operandResult}

def enclosing (outside : List String) : List Chain → List String
  | [] => outside
  | first :: _ => first.scope

def Cursor.scope (current : Cursor) : List String := enclosing current.outside current.chains

def shared (nested template : Value) : List String :=
  (atomVariables nested.erase).filter (atomVariables template.erase).contains

def install (outside : List String) : (value : Value) → List Chain → Option Cursor
  | .expression _ [.symbol "chain",nested,.var binder,template], saved =>
      install outside nested (⟨binder,template,enclosing outside saved ++ shared nested template⟩ :: saved)
  | .expression _ (.symbol "chain" :: _), _ => none
  | value, saved => some ⟨value,outside,saved,.functionResult⟩
termination_by value _ => sizeOf value

def Cursor.inherit (current : Cursor) (retained : List String) : Cursor :=
  match current.chains with
  | [] => {current with outside := current.outside ++ retained}
  | first :: later => {current with chains := {first with scope := first.scope ++ retained} :: later}

theorem Cursor.inherit_scope (current : Cursor) (retained : List String) :
    (current.inherit retained).scope = current.scope ++ retained := by
  cases current with
  | mk atom outside chains _finish => cases chains <;> rfl

/-- A chain creates one private binding and substitutes it into the
template. The ordinary bindings are not overwritten, even if they contain
the same spelling. The raw full-read rule controls reopening of marks. -/
def fill (name : String) (value template : Value) : Value :=
  RawBindingReadout.materialize [(name,.assigned value)] template

def resumeChain (outside : List String) (chain : Chain) (remaining : List Chain) (value : Value)
    (finish : Finish := .functionResult) : Option Cursor :=
  (install outside (fill chain.binder value chain.template) remaining).map
    (fun cursor => {cursor.inherit chain.scope with finish})

theorem resumed_chain_keeps_its_finish {outside : List String} {chain : Chain} {remaining : List Chain}
    {value : Value} {finish : Finish} {reached : Cursor}
    (installed : resumeChain outside chain remaining value finish = some reached) :
    reached.finish = finish := by
  obtain ⟨bare,_,rfl⟩ := Option.map_eq_some_iff.mp (show
    (install outside (fill chain.binder value chain.template) remaining).map
      (fun cursor => {cursor.inherit chain.scope with finish}) = some reached from installed)
  rfl

theorem chain_child_installed (outside : List String) (saved : List Chain) (headState : Spec.Eval.Entry.Status)
    (nested template : Value) (binder : String) :
    install outside (.expression headState [.symbol "chain",nested,.var binder,template]) saved =
      install outside nested (⟨binder,template,enclosing outside saved ++ shared nested template⟩ :: saved) := by
  rw [install]

inductive Terminal where
  | returned (value : Value)
  | runAgain (value : Value)

def complete (caller : Atom) (value : Value) : Terminal :=
  match value with
  | .expression _ [.symbol "return",returned] => .returned returned
  | other =>
    if embeddedInstruction other.erase then .runAgain other
    else .returned (.ofAtom (functionTerminalResult (some caller) other.erase))

theorem complete_returns_without_reading_again (caller : Atom) (status : Spec.Eval.Entry.Status) (value : Value) :
    complete caller (.expression status [.symbol "return",value]) = .returned value := rfl

theorem complete_noninstruction (caller : Atom) {value : Value} (terminal : embeddedInstruction value.erase = false)
    (notReturn : ∀ result, value.erase ≠ .expression [.symbol "return",result]) :
    complete caller value = .returned (.ofAtom (Atom.error caller (.symbol "NoReturn"))) := by
  have wrong : functionTerminalResult (some caller) value.erase = Atom.error caller (.symbol "NoReturn") := by
    unfold functionTerminalResult
    split
    · exact (notReturn _ ‹_›).elim
    · rfl
  unfold complete
  split
  · rename_i _ result
    exact (notReturn result.erase (by simp [Value.erase])).elim
  · simp only [terminal, Bool.false_eq_true, if_false, wrong]

#print axioms Cursor.inherit_scope
#print axioms chain_child_installed
#print axioms resumed_chain_keeps_its_finish
#print axioms complete_returns_without_reading_again
#print axioms complete_noninstruction

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames
