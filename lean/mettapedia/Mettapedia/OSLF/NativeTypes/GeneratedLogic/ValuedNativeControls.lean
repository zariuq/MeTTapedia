module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedNativeExecution
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedCoalitionExecution
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedControls
meta import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedNativeExecution
meta import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedCoalitionExecution
meta import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedControls

/-!
# Threshold evaluation of typed and graded native questions

The two-sort request model has a copying relation and a service allowing
both answers. A constant service has two distinct callers at its first
answer and none at the second. The last two controls exercise recursion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

namespace Native.Controls

open Mettapedia.GSLT.Coordination.CoalitionLogic (ThreeVal)
open Quantified.Requests
open Value

@[reducible] local instance (priority := 1200) : Lattice ThreeVal :=
  ThreeVal.instLinearOrder.toLattice
@[reducible] local instance (priority := 1200) : BoundedOrder ThreeVal := ThreeVal.instBoundedOrder

def outputs (n i : ℕ) : Query 0 :=
  .modal .someAll (.graded n .forward (.rule i)) (.atom (false,.typed output))

def callers : Query 0 :=
  .modal .someAll (.graded 2 .backward (.rule 2)) (.atom (false,.typed input))

def firstAnswer : Query 0 :=
  .fixed .least (.either (.atom (false,.named (.apply "No" [])))
    (.modal .everySome (.region (.along .forward (.rule 1))) (.variableAt 0)))

def alwaysRequest : Query 0 :=
  .fixed .greatest (.both (.atom (false,.typed input))
    (.modal .someAll (.region (.along .forward (.rule 0))) (.variableAt 0)))

def evaluate := run model Coalitions.values

theorem decision (p : Query 0) (x : Value) :
    evaluate p x .b = model.check p.formula x ∧ evaluate p x .t = model.check p.formula x :=
  ⟨run_eq_check _ Coalitions.cover (by decide) p x,run_eq_check _ Coalitions.cover (by decide) p x⟩

theorem two_or_one :
    evaluate (outputs 2 0) (request true) .b = true ∧
    evaluate (outputs 2 1) (request true) .b = false ∧
    evaluate (outputs 3 0) (request true) .t = false := by
  rw [(decision _ _).1,(decision _ _).1,(decision _ _).2]
  decide

theorem one_service_two_callers :
    evaluate callers (answer false) .t = true ∧ evaluate callers (answer true) .t = false := by
  rw [(decision _ _).2,(decision _ _).2]
  decide

theorem fixed_answers :
    evaluate firstAnswer (request false) .t = true ∧
    evaluate firstAnswer (request true) .t = false ∧
    evaluate alwaysRequest (request false) .b = false := by
  rw [(decision _ _).2,(decision _ _).2,(decision _ _).1]
  decide +kernel

#guard evaluate (outputs 2 0) (request false) .b && !(evaluate (outputs 2 1) (request false) .t)
#guard evaluate callers (answer false) .t && !(evaluate callers (answer true) .b)
#guard evaluate firstAnswer (request false) .t && !(evaluate firstAnswer (request true) .t)
#guard !(evaluate alwaysRequest (request false) .b)

end Native.Controls
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
