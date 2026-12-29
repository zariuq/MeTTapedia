module

public import Mettapedia.GSLT.Compilation.AnswerSearch.CompiledPrograms

/-!
# An equation program with a nonlinear output pattern and absence

Three facts give a mismatched pair and two equal pairs. Selecting
the diagonal emits the bound value twice. The test on the result
succeeds precisely when there was no matching occurrence. The
backward theorem concerns all initial worlds and all completed
PeTTa runs, including the version in which the first fact changes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PatternProgram

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program Equation)
open Eval (Control clauses)
open CompletedEquations PeTTaExecution
open Mettapedia.GSLT.Compilation.AnswerSearch.Stream

inductive Query where
  | rows | diagonal | missing

inductive Value where
  | unequal | equal | red | clear
  deriving DecidableEq

def input : Query → String
  | .rows => "rows"
  | .diagonal => "diagonal"
  | .missing => "missing"

def pair (x y : Atom) : Atom := .expression [.symbol "pair",x,y]

def encode : Value → Atom
  | .unequal => pair (.symbol "red") (.symbol "blue")
  | .equal => pair (.symbol "red") (.symbol "red")
  | .red => .symbol "red"
  | .clear => .symbol "clear"

def layout : Layout Query Value where
  head _ := "query"
  inputs q := [.symbol (input q)]
  encode := encode

def source (duplicates : Bool) : Definition Query Value
  | .rows => .alt (.give .unequal) (if duplicates then .alt (.give .equal) (.give .equal) else .fail)
  | .diagonal => .use .rows fun v => if v = .equal then .give .red else .fail
  | .missing => .absent .diagonal (.give .clear)

def invoke (q : Query) : Atom := .expression [.symbol "query", .symbol (input q)]

def literal (v : Value) : Atom := .expression [.symbol "quote", encode v]

def row (q : Query) (rhs : Atom) : Equation := ⟨"query",[.symbol (input q)],rhs⟩

def samePair := pair (.var "x") (.var "x")
def unpack : Atom := .expression [.symbol "let", samePair,invoke .rows,.var "x"]
def absent : Atom := .expression [.symbol "let", .expression [],
  .expression [.symbol "collapse",invoke .diagonal], .symbol "clear"]

def concrete (duplicates : Bool) : Program where
  declarations := []
  equations :=
    [row .rows (literal .unequal)] ++
    (if duplicates then [row .rows (literal .equal),row .rows (literal .equal)] else []) ++
    [row .diagonal unpack,row .missing absent]

theorem injective : Function.Injective layout.encode := by
  intro v u
  cases v <;> cases u <;> simp [layout,encode,pair]

theorem arity (duplicates : Bool) (q : Query) :
    OrdinaryCall (concrete duplicates) (layout.head q) (layout.inputs q) :=
  ⟨rfl,rfl,rfl,List.mem_cons_self⟩

theorem invocation (duplicates : Bool) (q : Query) :
    Body layout (concrete duplicates) (.call q) [] (invoke q) :=
  .call ⟨arity _ _,rfl,.cons (.symbol _) (.nil _)⟩

theorem diagonal (duplicates : Bool) :
    Body layout (concrete duplicates) (translate (source duplicates .diagonal)) [] unpack := by
  refine Body.pattern (invocation _ .rows) ?_ ?_
  · intro v miss
    cases v <;> first | rfl | simp [samePair,layout,encode,pair,SpaceSemantics.matchBinding,
      SpaceSemantics.matchValue,SpaceSemantics.matchValue.matchValues,matchAtom,
      Subst.lookup,List.find?] at miss
  · intro v bound matched
    cases v <;> simp [samePair,layout,encode,pair,SpaceSemantics.matchBinding,
      SpaceSemantics.matchValue,SpaceSemantics.matchValue.matchValues,matchAtom,
      Subst.lookup,List.find?] at matched
    subst bound
    exact .bound rfl

theorem realizes (duplicates : Bool) :
    Implements layout (concrete duplicates) (compile (source duplicates)) where
  arity := arity duplicates
  rows q := by
    have rows : layout.rows (concrete duplicates) q =
        match q with
        | .rows => [.evaluate [] (literal .unequal)] ++
          (if duplicates then [.evaluate [] (literal .equal),.evaluate [] (literal .equal)] else [])
        | .diagonal => [.evaluate [] unpack]
        | .missing => [.evaluate [] absent] := by
      cases duplicates <;> cases q <;>
        simp [layout,Layout.rows,concrete,row,clauses,input,
          SpaceSemantics.matchValue.matchValues,SpaceSemantics.matchValue,matchAtom]
    rw [rows]
    cases q with
    | rows =>
      cases duplicates with
      | false =>
        exact .join (left := [_]) (right := []) (.one (.quote rfl)) .none
      | true =>
        exact .join (left := [_]) (right := [_,_]) (.one (.quote rfl))
          (.join (left := [_]) (right := [_]) (.one (.quote rfl)) (.one (.quote rfl)))
    | diagonal => exact .one (diagonal _)
    | missing => exact .one (.absent (invocation _ .diagonal) (.literal rfl))

theorem exact_result (duplicates : Bool) (q : Query) (w z : World) (b : Multiset Value) :
    ReturnsBag layout (concrete duplicates) q w b z ↔
      (source duplicates).Ends .written q b ∧ w = z :=
  compiled_bag_iff (realizes duplicates) injective b

theorem outputs (w : World) :
    ReturnsBag layout (concrete true) .diagonal w {.red,.red} w ∧
    ReturnsBag layout (concrete true) .missing w 0 w ∧
    ReturnsBag layout (concrete false) .missing w {.clear} w := by
  refine ⟨(exact_result ..).mpr ⟨?_,rfl⟩,(exact_result ..).mpr ⟨?_,rfl⟩,
    (exact_result ..).mpr ⟨?_,rfl⟩⟩
  · exact (compiled_iff ..).mpr ⟨[.red,.red],2,rfl,rfl⟩
  · exact (compiled_iff ..).mpr ⟨[],3,rfl,rfl⟩
  · exact (compiled_iff ..).mpr ⟨[.clear],3,rfl,rfl⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.PatternProgram
