module

public import Mettapedia.Machines.Cursor.EntryOrder

/-!
# An effect can observe loss of order even with exactly the same matches

Two left occurrences match the same two right occurrences. While
processing the first left occurrence both right rows are removed.
The second reading can reconstruct exactly the same bag of rows from
the journal and still reverse the order of its two effects.
-/

@[expose] public section

namespace Mettapedia.Machines.Cursor.EntryOrder.Controls

open Mettapedia.Languages.MeTTa.PeTTa.LibTransform

def later : Window := ⟨[],[1,0]⟩

theorem after_removing_both :
    Relation.ReflTransGen (Edit 2) ⟨[0,1],[]⟩ later := by
  have one : Edit 2 ⟨[0,1],[]⟩ ⟨[0],[1]⟩ :=
    .remove (l := [0]) (r := []) (x := 1)
  have two : Edit 2 ⟨[0],[1]⟩ ⟨[],[0,1]⟩ :=
    .remove (l := []) (r := []) (x := 0)
  exact ((Relation.ReflTransGen.single one).tail two).tail
    (.enumerate (List.Perm.swap _ _ []))

def pairs (second : List ℕ) :=
  [(2,11),(2,10)] ++ second.reverse.map (fun k => (1,10+k))

def record (row : ℕ × ℕ) : Search (List ℕ) (ℕ × ℕ) :=
  fun world =>
    let next := if row.2 = 10 then row.1 :: world else world.erase row.1
    .answer row next .done

def observe (xs : List ℕ) := ((Search.superpose (pairs xs)).bind record []).drain

theorem rank_repair : (rebuild 2 later).1 = [0,1] := by
  have ordered : Step.StableRuns.Ordered id [0,1] := by simp [Step.StableRuns.Ordered]
  have start := opening (cut := 2) ordered (by simp)
  exact ((start.after after_removing_both).ordered ordered).1

theorem same_bag :
    (observe (keep 2 later ++ later.lost)).1.Perm (observe [0,1]).1 := by
  change List.Perm [(2,11),(2,10),(1,10),(1,11)] [(2,11),(2,10),(1,11),(1,10)]
  exact .cons _ (.cons _ (.swap _ _ _))

theorem wrong_state :
    (observe (keep 2 later ++ later.lost)).2 = [2] ∧
    (observe [0,1]).2 = [1,2] := by decide

theorem corrected :
    observe (rebuild 2 later).1 = observe [0,1] ∧ (observe (rebuild 2 later).1).2 = [1,2] := by
  rw [rank_repair]
  exact ⟨rfl,wrong_state.2⟩

/-- A new occurrence with identical data is still outside the read. -/
theorem late_copy :
    let read : ℕ → ℕ := fun _ => 5
    ((rebuild 2 ⟨[1,2],[0]⟩).1.map read) = [5,5] ∧
    ((rebuild 2 ⟨[0,1,2],[]⟩).1.map read) = [5,5] := by
  have asc : Step.StableRuns.Ordered id [0,1] := by simp [Step.StableRuns.Ordered]
  have add : Edit 2 ⟨[0,1],[]⟩ ⟨[0,1,2],[]⟩ := .add (by decide)
  have del : Edit 2 ⟨[0,1,2],[]⟩ ⟨[1,2],[0]⟩ := .remove (l := []) (r := [1,2]) (x := 0)
  have ready := (opening asc (cut := 2) (by simp)).step add
  rw [((ready.step del).ordered asc).1,(ready.ordered asc).1]
  decide

end Mettapedia.Machines.Cursor.EntryOrder.Controls
