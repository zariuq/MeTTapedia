module

public import Mettapedia.Languages.MeTTa.Relay.ClauseRevision

/-! # Kernel replay of the four-clause handoff and occurrence edits

This checks independently authored syntax trees. It does not assert
that the external program parsed a particular TPTP text correctly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.ObservationHandoff

open Mettapedia.Logic.LP ClauseModels Addressed
open Mettapedia.Languages.MeTTa.Relay.ClauseArticle Revision

def alphabet : Alphabet :=
  ⟨[("cnf.a",0),("cnf.b",0)], [("cnf.p",1),("cnf.q",1),("cnf.r",1)]⟩
def a : Expr := .node "cnf.a" []
def b : Expr := .node "cnf.b" []
def p (x : Expr) := Expr.node "cnf.p" [x]
def q (x : Expr) := Expr.node "cnf.q" [x]
def r (x : Expr) := Expr.node "cnf.r" [x]

def inputs : Inputs := [
  (0,[(true,p a)]),
  (1,[(false,p (.slot 0)),(true,q (.slot 0))]),
  (1,[(false,q (.slot 0)),(true,r (.slot 0))]),
  (0,[(false,r b)])]

def query : Inputs := inputs ++ [(0,[(false,r a)])]
def trace : List Instruction :=
  [.resolve 1 0 0 0, .resolve 5 0 2 0, .resolve 6 0 4 0]

theorem handoff_valid : refutes alphabet query trace = true := by decide +kernel

theorem impossible_with_counter :
    ∃ cs, decode alphabet query = some cs ∧
      ∀ (M : Type*) [s : (FirstOrderBridge.language (sig alphabet)).Structure M] [Nonempty M],
        ¬ @Models _ cs M s :=
  refutes_sound _ _ _ handoff_valid

def table (first : Bool) : Diagram :=
  ⟨2, [("cnf.a",[0]),("cnf.b",[1])],
    [("cnf.p",[first,false]),("cnf.q",[first,false]),("cnf.r",[first,false])]⟩

theorem before_after :
    satisfies alphabet inputs (table true) = true ∧
    satisfies alphabet inputs (table false) = false ∧
    satisfies alphabet query.tail (table false) = true ∧
    satisfies alphabet (inputs.tail ++ [(0,[(true,r a)])]) (table true) = true := by
  decide +kernel

/-- Drop root 0. Keep the two links, denial, and the counter-assumption. -/
def withdraw : Link := fun i => if i = 0 ∨ i ≥ 5 then none else some (i-1)

def withIndependent : List Instruction :=
  [.resolve 1 0 0 0, .resolve 2 1 3 0, .resolve 5 0 2 0, .resolve 7 0 4 0]

theorem withdrawal_control :
    refutes alphabet query withIndependent = true ∧
    (carry 5 4 withdraw trace).length = 0 ∧
    (carry 5 4 withdraw withIndependent).map ports = [[1,2]] ∧
    refutes alphabet query.tail (carry 5 4 withdraw withIndependent) = false ∧
    (carry 5 5 withdraw trace).length = 0 := by
  decide +kernel

#print axioms impossible_with_counter
#print axioms before_after
#print axioms withdrawal_control
end Mettapedia.Validation.MeTTa.Relay.ObservationHandoff
