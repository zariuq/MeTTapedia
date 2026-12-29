module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedCoalitionExecution
meta import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedCoalitionExecution
meta import Mettapedia.GSLT.Coordination.CoalitionLogic.Semitopology3Valued
public import Mathlib.Order.BooleanAlgebra.Defs

/-!
# Controls for coupled threshold execution

In a two-out-of-three quorum the lower and upper thresholds depend
on one another. The named source equations have independent semantic
proofs. The translated Boolean machine computes the same answers.
A two-register system exercises genuine mutual recursion. Finally an
incomparable pair of contributions explains the finite join table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

namespace Coalitions

open Mettapedia.GSLT.Coordination
open CoalitionLogic (ArbitrarySemitopology ThreeVal)

@[reducible] local instance (priority := 1200) : Preorder ThreeVal := finiteOrder
@[reducible] local instance (priority := 1200) : SemilatticeSup ThreeVal :=
  ThreeVal.instLinearOrder.toLattice.toSemilatticeSup
@[reducible] local instance (priority := 1200) : OrderBot ThreeVal := ThreeVal.instBoundedOrder.toOrderBot

namespace Controls

def votes (xs : List (Fin 3)) : Bool := xs.isEmpty || decide (2 ≤ xs.toFinset.card)

def majority := CoalitionLogic.thresholdSemitopology (Fin 3) 2 (by decide) (by decide)

theorem votes_iff (xs : List (Fin 3)) :
    votes xs = true ↔ majority.actionable {x | x ∈ xs} := by
  have asSet : {x | x ∈ xs} = (xs.toFinset : Set (Fin 3)) := by ext; simp
  change _ ↔ {x | x ∈ xs} = ∅ ∨ 2 ≤ ({x | x ∈ xs} : Set (Fin 3)).ncard
  rw [asSet,Set.ncard_coe_finset]
  simp [votes]
  apply or_congr _ Iff.rfl
  cases xs with
  | nil => simp
  | cons a xs =>
    exact iff_of_false (by simp) (Set.nonempty_iff_ne_empty.mp ⟨a,List.mem_cons_self⟩)

def valuation (_ : Unit) (i : Fin 3) : ThreeVal := if i = 0 then .t else .b
def prior (_ : Fin 2) (_ : Fin 3) : ThreeVal := .b
abbrev Q := CoalitionLogic.Formula Unit (Fin 2)
def restrictToTrue : Q := .mu 0 (.isTrue (.or (.atom ()) (.existsQuorum (.var 0))))
def promoteValid : Q := .mu 0 (.or (.atom ()) (.isValid (.existsQuorum (.var 0))))
def alternation : Q := .nu 0 (.and (.var 0)
  (.isTrue (.or (.atom ()) (.mu 1 (.or (.atom ()) (.existsQuorum (.var 1)))))))

def test := check (List.finRange 3) votes valuation prior

theorem test_iff (p : Q) (x : Fin 3) (v : ThreeVal) :
    test p x v = true ↔ v ≤ CoalitionLogic.Formula.eval majority valuation prior p x :=
  check_iff majority List.mem_finRange votes_iff valuation prior p x v

theorem threshold_separation :
    test restrictToTrue 1 .b = false ∧ test promoteValid 1 .t = true ∧
    test alternation 0 .t = true ∧ test alternation 1 .b = false := by
  obtain ⟨_,second,third,fourth,fifth,_⟩ :=
    CoalitionLogic.Controls.coupled_fixpoint_with_isTrue_and_isValid_control
  rw [← Bool.not_eq_true,test_iff,test_iff,test_iff,← Bool.not_eq_true,test_iff]
  change CoalitionLogic.Formula.eval majority valuation prior restrictToTrue 1 = .f at second
  change CoalitionLogic.Formula.eval majority valuation prior promoteValid 1 = .t at third
  change CoalitionLogic.Formula.eval majority valuation prior alternation 0 = .t at fourth
  change CoalitionLogic.Formula.eval majority valuation prior alternation 1 = .f at fifth
  rw [second,third,fourth,fifth]
  decide

#guard !(test restrictToTrue 1 .b) && test promoteValid 1 .t
#guard test alternation 0 .t && !(test alternation 1 .b)

abbrev PairTerm := Term Unit Unit ThreeVal 2

def upward : Fin 2 → PairTerm :=
  Fin.cons (unary ThreeVal.TB ThreeVal.TB_monotone (.var 1))
    (fun _ => binary ThreeVal.kOr ThreeVal.kOr_mono (.var 0) (constant .b))

def downward : Fin 2 → PairTerm :=
  Fin.cons (unary ThreeVal.T ThreeVal.T_monotone (.var 1))
    (fun _ => binary ThreeVal.kAnd ThreeVal.kAnd_mono (.var 0) (constant .b))

def coupled (mode : Fixpoint) (pair : Fin 2 → PairTerm) (i : Fin 2) (threshold : ThreeVal) : Bool :=
  let machine := load [()] values (fun _ _ : Unit => [[()]]) (fun _ _ : Unit => ThreeVal.b)
  machine.run (translate (table values) (.block (n := 0) mode i pair)) Fin.elim0 () threshold

theorem coupled_opposites :
    coupled .least upward 0 .t = true ∧ coupled .least upward 1 .t = true ∧
    coupled .greatest downward 0 .b = false ∧ coupled .greatest downward 1 .b = false := by
  decide +kernel

theorem distinct_extrema :
    coupled .least (fun i => .var (Fin.rev i)) 1 .b = false ∧
    coupled .greatest (fun i => .var (Fin.rev i)) 1 .t = true := by
  decide +kernel

def square : List (Bool × Bool) := [(false,false),(true,false),(false,true),(true,true)]

def leftOrRight (x : Bool × Bool) : Bool := x == (true,false) || x == (false,true)

/-- Neither contributor individually attains the greatest threshold.
Together their join does, while the empty join attains only bottom. -/
theorem incomparable :
    leftOrRight (true,true) = false ∧ joinCheck (joins square) leftOrRight (true,true) = true ∧
    joinCheck (joins square) (fun _ => false) (false,false) = true ∧
    joinCheck (joins square) (fun _ => false) (true,false) = false := by decide +kernel

end Controls
end Coalitions
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
