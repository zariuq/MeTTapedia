module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedAuthoredFrames
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

import all Mettapedia.GSLT.Compilation.EvaluationGuardedAuthoredFrames
import all Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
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

/-! # Named evaluation visits as premised Transform calls

Each visit requests evaluation at the declared sort of its operand. Its
private return replaces that operand in the remainder of the source word.
The terminal body supplies the language's separate root and value policy.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredPrivateCalls
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationStructuralValues.Physical (Port replaced)
open Hosting.Premises.CallReturn
open ClosedPremises.Reference.Frames (LocalVisits Plan readPorts)

abbrev Request := String × String × Pattern
abbrev Operands (g : GrammarRule) := Fin g.params.length → Pattern
abbrev Code (Test : Type) := Body Request Pattern Test
abbrev Events (Test RuleId : Type) := List (Event Request Pattern Test RuleId)

def request {g : GrammarRule} (mode : String) (port : Port g) (args : Operands g) : Request :=
  (mode,port.sort,args port.index)

/-- Compile a visit word to dependent calls. A decoded reply fills the
requested field before the suffix runs. -/
def bodyWith {g : GrammarRule} {Q V Test : Type} (ask : Port g → Operands g → Q)
    (read : V → Option Pattern) (finish : Operands g → Body Q V Test) :
    List (Port g) → Operands g → Body Q V Test
  | [],args => finish args
  | p :: ps,args => .invoke (ask p args) fun reply =>
    match read reply with
    | none => .refuse
    | some v => bodyWith ask read finish ps (replaced args p v)

def body {g : GrammarRule} {Test : Type} (mode : String) (finish : Operands g → Code Test) :
    List (Port g) → Operands g → Code Test :=
  bodyWith (request mode) some finish

def authoredBody (p : EvaluationLocalWords.Program) (mode : String) (g : GrammarRule)
    {Test : Type} (finish : Operands g → Code Test) (args : Operands g) : Option (Code Test) :=
  (readPorts p mode g).map (fun ports => body mode finish ports args)

/-- The source visits, read in order, and the precise list of child and
return events each contributes. The terminal computation is independent
of these visits. -/
inductive VisitsWith {g : GrammarRule} {Q V Test RuleId : Type}
    (program : Program Q V Test RuleId) (ask : Port g → Operands g → Q) (read : V → Option Pattern) :
    List (Port g) → Operands g → Operands g → List (Event Q V Test RuleId) → Prop where
  | nil (args : Operands g) : VisitsWith program ask read [] args args []
  | field {port : Port g} {ports : List (Port g)} {args after : Operands g}
      {reply : V} {value : Pattern} {child rest : List (Event Q V Test RuleId)}
      (returned : Evaluation program (.call (ask port args)) reply child)
      (decoded : read reply = some value)
      (remaining : VisitsWith program ask read ports (replaced args port value) after rest) :
      VisitsWith program ask read (port :: ports) args after (.push (ask port args) :: child ++ .pop reply :: rest)

abbrev Visits {g : GrammarRule} {Test RuleId : Type}
    (program : Program Request Pattern Test RuleId) (mode : String) :=
  VisitsWith program (request (g := g) mode) some

theorem bodyWith_iff {g : GrammarRule} {Q V Test RuleId : Type} (program : Program Q V Test RuleId)
    (ask : Port g → Operands g → Q) (read : V → Option Pattern) (finish : Operands g → Body Q V Test)
    (ports : List (Port g)) (args : Operands g) (answer : V) (events : List (Event Q V Test RuleId)) :
    Evaluation program (.run (bodyWith ask read finish ports args)) answer events ↔
      ∃ after visits final, VisitsWith program ask read ports args after visits ∧
        Evaluation program (.run (finish after)) answer final ∧ events = visits ++ final := by
  induction ports generalizing args events with
  | nil =>
    constructor
    · intro result
      exact ⟨args,[],events,.nil args,result,rfl⟩
    · rintro ⟨after,visited,final,visits,ran,rfl⟩
      cases visits
      exact ran
  | cons port ports ih =>
    constructor
    · intro ran
      cases ran with
      | @invoke _ _ reply _ _ _ child later =>
        cases decoded : read reply with
        | none =>
          simp only [decoded] at later
          cases later
        | some value =>
          simp only [decoded] at later
          obtain ⟨after,visited,final,visits,finished,rfl⟩ := (ih _ _).mp later
          exact ⟨after,_,final,.field child decoded visits,finished,by simp [List.append_assoc]⟩
    · rintro ⟨after,visited,final,visits,finished,rfl⟩
      cases visits with
      | @field _ _ _ _ reply _ _ rest child decoded later =>
        have tail := (ih _ _).mpr ⟨after,_,final,later,finished,rfl⟩
        have next : Evaluation program (.run (match read reply with
          | none => .refuse
          | some v => bodyWith ask read finish ports (replaced args port v))) answer (rest ++ final) := by
          rw [decoded]
          exact tail
        simpa [bodyWith,List.append_assoc] using (Evaluation.invoke child next)

theorem body_iff {g : GrammarRule} {Test RuleId : Type} (program : Program Request Pattern Test RuleId)
    (mode : String) (finish : Operands g → Code Test) (ports : List (Port g)) (args : Operands g)
    (answer : Pattern) (events : Events Test RuleId) :
    Evaluation program (.run (body mode finish ports args)) answer events ↔
      ∃ after visits final, Visits program mode ports args after visits ∧
        Evaluation program (.run (finish after)) answer final ∧ events = visits ++ final :=
  bodyWith_iff program (request mode) some finish ports args answer events

/-- Every resolved authored visit word has a call body. Its completed
executions preserve the child evidence and the independent terminal
body's event order in both directions. -/
theorem authored_calls {p : EvaluationLocalWords.Program} {mode : String} (source : LocalVisits p mode)
    {g : GrammarRule} (declared : g ∈ p.presentation.terms) (plan : Plan p mode g.label)
    {Test RuleId : Type} (program : Program Request Pattern Test RuleId) (finish : Operands g → Code Test)
    (args : Operands g) :
    ∃ ports code, readPorts p mode g = some ports ∧ authoredBody p mode g finish args = some code ∧
      ∀ answer events,
        Walk program ⟨.run code,[]⟩ events ⟨.returned answer,[]⟩ ↔
          ∃ after visits final, Visits program mode ports args after visits ∧
            Evaluation program (.run (finish after)) answer final ∧ events = visits ++ final := by
  obtain ⟨ports,_,read⟩ := source.ports declared plan
  refine ⟨ports,body mode finish ports args,read,by simp [authoredBody,read],?_⟩
  intro answer events
  exact (walk_iff program).trans (body_iff program mode finish ports args answer events)

end Mettapedia.GSLT.Compilation.EvaluationAuthoredPrivateCalls

end
