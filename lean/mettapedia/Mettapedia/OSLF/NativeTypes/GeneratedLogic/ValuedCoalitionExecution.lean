module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedCoalitions
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ThresholdMachine

/-!
# An executable threshold test for every finite coalition model

A decision for actionability on lists and a covering list of worlds
suffice. Read nonempty actionable rows as quorums, and actionable rows
containing the current world as neighborhoods. The same Boolean machine
handles both crisp tests and arbitrarily nested alternations.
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

variable {X : Type z} {Atom : Type u} {Name : Type v}

def rows [DecidableEq X] (worlds : List X) (actionable : List X → Bool) : Region → X → List (List X)
  | .global,_ => [worlds]
  | .quorum,_ => worlds.sublists.filter (fun row => !row.isEmpty && actionable row)
  | .near,x => worlds.sublists.filter (fun row => row.contains x && actionable row)

theorem sublists_cover {worlds : List X} (full : ∀ x, x ∈ worlds) (c : Set X) :
    ∃ row ∈ worlds.sublists, c = {x | x ∈ row} := by
  classical
  refine ⟨worlds.filter (fun x => decide (x ∈ c)),List.mem_sublists.mpr List.filter_sublist,?_⟩
  ext x
  simp [full x]

private theorem present_iff (row : List X) : (!row.isEmpty) = true ↔ {y | y ∈ row}.Nonempty := by
  cases row with
  | nil => simp
  | cons x xs => exact iff_of_true rfl ⟨x,List.mem_cons_self⟩

theorem rows_exact [DecidableEq X] (T : ArbitrarySemitopology X)
    {worlds : List X} {actionable : List X → Bool} (full : ∀ x, x ∈ worlds)
    (test : ∀ row, actionable row = true ↔ T.actionable {x | x ∈ row}) :
    family (rows worlds actionable) = frame T := by
  funext l x
  ext c
  change (∃ row ∈ rows worlds actionable l x, c = {y | y ∈ row}) ↔ c ∈ frame T l x
  cases l with
  | global =>
    have all : {y | y ∈ worlds} = Set.univ := Set.eq_univ_of_forall full
    simp [rows,frame,all]
  | quorum =>
    constructor
    · rintro ⟨row,present,rfl⟩
      simp only [rows,List.mem_filter,Bool.and_eq_true,present_iff] at present
      exact ⟨present.2.1,(test _).mp present.2.2⟩
    · intro h
      obtain ⟨row,mem,rfl⟩ := sublists_cover full c
      refine ⟨row,List.mem_filter.mpr ⟨mem,?_⟩,rfl⟩
      exact Bool.and_eq_true_iff.mpr ⟨(present_iff _).mpr h.1,(test _).mpr h.2⟩
  | near =>
    constructor
    · rintro ⟨row,present,rfl⟩
      simp only [rows,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem] at present
      exact ⟨present.2.1,(test _).mp present.2.2⟩
    · intro h
      obtain ⟨row,mem,rfl⟩ := sublists_cover full c
      exact ⟨row,List.mem_filter.mpr ⟨mem,Bool.and_eq_true_iff.mpr
        ⟨List.contains_iff_mem.mpr h.1,(test _).mpr h.2⟩⟩,rfl⟩

variable [DecidableEq X] [DecidableEq Name]

def check (worlds : List X) (actionable : List X → Bool)
    (val : Atom → X → ThreeVal) (free : Name → X → ThreeVal)
    (p : CoalitionLogic.Formula Atom Name) (x : X) (threshold : ThreeVal) : Bool :=
  (load worlds values (rows worlds actionable) (interpretation val free)).run
    (translate (table values) (compile p)) (inputBits Fin.elim0) x threshold

theorem check_iff (T : ArbitrarySemitopology X) {worlds : List X}
    {actionable : List X → Bool} (full : ∀ x, x ∈ worlds)
    (test : ∀ row, actionable row = true ↔ T.actionable {x | x ∈ row})
    (val : Atom → X → ThreeVal) (free : Name → X → ThreeVal)
    (p : CoalitionLogic.Formula Atom Name) (x : X) (threshold : ThreeVal) :
    check worlds actionable val free p x threshold = true ↔
      threshold ≤ CoalitionLogic.Formula.eval T val free p x := by
  unfold check
  rw [execute full cover,rows_exact T full test,faithful]

end Coalitions
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
