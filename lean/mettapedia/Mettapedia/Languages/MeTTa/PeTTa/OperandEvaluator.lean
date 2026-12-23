module

public import Mettapedia.Languages.MeTTa.PeTTa.OperandSupport
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.LanguageDef

/-!
# PeTTa control rules with binder-machine operands

The authored control rules can ask for substitution at a variable,
a raw argument and a quotation. Each such query
executes a Transform abstraction applied to its captured arguments.
The control rules retain their order, including all effects and failures.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.BoundOperands

open OSLFCore (Atom)
open SpaceSemantics (Program)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Compilation.Uniform
open ConfigurationLanguageDef (language encoded relationEnv relationRows atom? bindings? results)

def evaluate (bindings expression : Pattern) := results do
  let value ← specialize (← bindings? bindings) (← atom? expression)
  return [bindings,expression,encoded value]

def rows (p : Program) (name : String) (args : List Pattern) : List (List Pattern) :=
  match name,args with
  | "petta-substitute",[bindings,expression,_] => evaluate bindings expression
  | _,_ => relationRows p name args

theorem evaluate_eq (p : Program) (bindings expression target : Pattern) :
    evaluate bindings expression = relationRows p "petta-substitute" [bindings,expression,target] := by
  change _ = results (do
    return [bindings,expression,encoded
      (Mettapedia.Languages.ProcessCalculi.MORK.applySubst (← bindings? bindings) (← atom? expression))])
  simp only [evaluate,specialize_eq]
  rfl

theorem rows_eq (p : Program) : rows p = relationRows p := by
  funext name args
  unfold rows
  split
  · exact evaluate_eq _ _ _ _
  · rfl

def environment (p : Program) : RelationEnv := { tuples := rows p }

theorem environment_eq (p : Program) : environment p = relationEnv p := by
  rw [environment,rows_eq,relationEnv]

def successors (p : Program) (row : Pattern) :=
  ExecutableQueryRules.successorPatterns (environment p) language ExecutableOnTheStep.rules row

theorem successors_eq (p : Program) : successors p = ExecutableOnTheStep.successors p := by
  funext row
  rw [successors,environment_eq,ExecutableOnTheStep.successors]

def execute (p : Program) : Nat → Pattern → Option Eval.Outcome :=
  ExecutableOnTheStep.drive fun row => (successors p row).head?

theorem execute_eq (p : Program) : execute p = ExecutableOnTheStep.run p := by
  rw [execute,successors_eq,ExecutableOnTheStep.run]

def fires (p : Program) (s : Effects.State) (cells : List String) (e : Atom) (fuel : Nat) :=
  execute p fuel (ConfigurationEncoding.encode (Eval.start s e) cells)

theorem fires_eq (p : Program) (s : Effects.State) (cells : List String) (e : Atom) (fuel : Nat) :
    fires p s cells e fuel = Serial.Presentation.fires p s cells e fuel := by
  rw [fires,execute_eq,Serial.Presentation.fires]

theorem observation (p : Program) (s : Effects.State) (cells : List String) (e : Atom) (fuel : Nat)
    (vacant : NamedSpaces.Store.EmptyTail s [])
    (covers : ∀ name, name ∉ cells → s.cells name = none) :
    fires p s cells e fuel = some (Eval.run p fuel (Eval.start s e)) := by
  rw [fires,execute_eq]
  exact ExecutableOnTheStep.run_eq p fuel (Eval.start s e) cells vacant covers

end Mettapedia.Languages.MeTTa.PeTTa.BoundOperands
