module

public import Mettapedia.Machines.Cursor.IntegerPosting

/-!
# Controls for index selection with large integers

The same integer can be an evaluated binary value, an existing decimal
record, or a representable floating value. The latter is an observer of
numeric promotion. It must not be excluded by a physical key.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.IntegerPosting.Controls

open TermPathPosting (Term)
open RigidPosting (Projection candidate Read Silent)

def big : Int := 2^64

def table : Nat → Scalar
  | 0 => .wide big (.binary big)
  | 1 => .wide big (.decimal big.repr)
  | 2 => .wide (-big) (.decimal (-big).repr)
  | 3 => .other (.fin big)
  | _ => .word 0

theorem valid (i : Nat) : WellFormed (table i) := by
  match i with
  | 0 | 1 | 2 => exact ⟨by unfold fits; decide +kernel,rfl⟩
  | 3 => trivial
  | n+4 => exact show fits 0 by unfold fits; decide +kernel

/-- Two distinct encodings are enough for the positive and negative
test cases. Collisions are allowed. -/
def tokenCode : Token → Nat
  | .decimal s => if s = big.repr then 1 else 2
  | _ => 0

def simple : Term → Nat
  | .node [.key k] => k
  | _ => 0

def plan : Plan := ⟨table,tokenCode,simple,[1]⟩

def row (x : Term) : Term := .node [.key 4,.node [x]]

def source : List (Nat × Term) :=
  [(8,row (.key 1)),(2,row (.key 2)),(7,row (.key 3)),(3,row (.var 1)),(1,row (.key 1))]

def positions (p : Projection) :=
  (source.filter (fun r => candidate p (row (.key 0)) r.2)).map Prod.fst

theorem occurrences : positions plan.projection = [8,7,3,1] := by
  simp only [positions,source,List.filter_cons,List.filter_nil]
  simp [plan, row, Plan.projection, RigidPosting.candidate, RigidPosting.key,
    RigidPosting.part, RigidPosting.relabel, RigidPosting.closed, token, table, simple,
    tokenCode, IntegerLeafReuse.spelling, Int.repr_inj,big]

theorem collision : positions {plan.projection with bucket := fun _ => 0} =
    [8,2,7,3,1] := by
  simp only [positions,source,List.filter_cons,List.filter_nil]
  simp [plan, row, Plan.projection, RigidPosting.candidate, RigidPosting.key,
    RigidPosting.part, RigidPosting.closed, token, table,
    tokenCode, IntegerLeafReuse.spelling, Int.repr_inj,big]

theorem decimal_agrees : meets (table 0) (table 1) := by
  simp [meets,number,table,PeTTaLeafEquality.valueEq]

theorem floating_agrees : meets (table 0) (table 3) := by
  simp [meets,number,table,PeTTaLeafEquality.valueEq]

theorem opposed : ¬ meets (table 0) (table 2) := by
  simp [meets,number,table,PeTTaLeafEquality.valueEq,big]

/-- Force a different key on the floating encoding. This loses the row
even though the leaf has the same value. -/
def wrong : Projection := { plan.projection with
  label := fun i => if i = 3 then some 0 else plan.projection.label i }

theorem would_miss :
    ¬ RigidPosting.Admissible plan.agree wrong ∧ positions wrong = [8,3,1] := by
  constructor
  · intro h
    have bad : 1 = 0 := h (i := 0) (j := 3) floating_agrees (by simp [wrong,plan,Plan.projection,table,token,tokenCode,IntegerLeafReuse.spelling]) rfl
    contradiction
  · simp only [positions,source,List.filter_cons,List.filter_nil]
    simp [wrong, plan, row, Plan.projection, RigidPosting.candidate, RigidPosting.key,
    RigidPosting.part, RigidPosting.relabel, RigidPosting.closed, token, table, simple,
    tokenCode, IntegerLeafReuse.spelling, Int.repr_inj,big]

def count : Read Nat := ⟨row (.key 0),source,0,fun n _ => n+1⟩

theorem observable_visits :
    RigidPosting.run plan.projection count = 4 ∧ RigidPosting.scan count = 5 ∧
      ¬ Silent plan.agree count := by
  have visits : RigidPosting.run plan.projection count = 4 := by
    simp only [RigidPosting.run,count,source,List.filter_cons,List.filter_nil]
    simp [plan, row, Plan.projection, RigidPosting.candidate, RigidPosting.key,
    RigidPosting.part, RigidPosting.relabel, RigidPosting.closed, token, table, simple,
    tokenCode, IntegerLeafReuse.spelling, Int.repr_inj,big]
  have all : RigidPosting.scan count = 5 := rfl
  refine ⟨visits,all,?_⟩
  intro quiet
  have eq := plan.observations valid quiet
  omega

/-- A deleted record may already be gone. A missing live record is a
different observation from a deleted position. -/
theorem removed :
    RigidPosting.resolve (fun i => i != 2) (fun _ => none) [2] = some [] ∧
    RigidPosting.resolve (fun _ => true) (fun _ => none) [2] = none := by
  simp [RigidPosting.resolve]

/-- With two live rows the order in a key's posting need not be the
order delivered by another index. Equal payloads still have distinct
positions. -/
theorem two_positions :
    let a := (8,row (.key 1))
    let b := (1,row (.key 1))
    List.Perm [a,b] [b,a] ∧
      ([a,b].map Prod.fst).head? ≠ ([b,a].map Prod.fst).head? := by
  exact ⟨List.Perm.swap ..,by decide +kernel⟩

end Mettapedia.Machines.Cursor.IntegerPosting.Controls

