module

public import Mettapedia.Languages.MeTTa.SpacePlanBasisKinds

/-!
# Live moves that preserve one read and change another

In particular a map can keep every future match while changing what
a positional read sees. Queue removal below is a client of the same
engine operations and the same plan, directed by the previous peek.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpacePlanBasis

open SpaceKindEngine
open SpaceKindRefinement
open SpaceKindTheories (Resolution)
open SpaceKinds (End)
open SpaceKindContracts (peekAt queue stack)

universe u v
variable {α : Type u}

/-- The empty queue takes no row. The total command interface allows
a miss on any supplied default in that case. -/
def takeFront (default : α) (seen : List α) : Option α → List α × Command α
  | none => (seen,.remove default)
  | some x => (seen ++ [x],.remove x)

/-- Every ordered engine supports this queue reader from its present
position. Repeated values are separate occurrences. -/
theorem queue_run [DecidableEq α] {E : Engine.{u, v} α} (laws : E.LogLaws)
    (default : α) (n : Nat) (s : E.State) (seen : List α) :
    let next := (advance bagPlan E (peekAt queue.access) (takeFront default))^[n] (seen,s)
    next.1 = seen ++ (E.rows s).take n ∧ E.rows next.2 = (E.rows s).drop n := by
  induction n generalizing s seen with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases rows : E.rows s with
    | nil =>
      have step : advance bagPlan E (peekAt queue.access) (takeFront default) (seen,s) =
          (seen,E.erase s default) := by
        change ((takeFront default seen (peekAt .front (E.rows s))).1,
          (bagPlan.over E).step s (takeFront default seen (peekAt .front (E.rows s))).2) = _
        rw [rows]
        rfl
      rw [step]
      simpa [laws.rows_erase,rows] using ih (E.erase s default) seen
    | cons x xs =>
      have step : advance bagPlan E (peekAt queue.access) (takeFront default) (seen,s) =
          (seen ++ [x],E.erase s x) := by
        change ((takeFront default seen (peekAt .front (E.rows s))).1,
          (bagPlan.over E).step s (takeFront default seen (peekAt .front (E.rows s))).2) = _
        rw [rows]
        rfl
      rw [step]
      simpa [laws.rows_erase,rows] using ih (E.erase s x) (seen ++ [x])

namespace Controls

theorem queue_positive :
    let n := (advance bagPlan (listEngine Nat) (peekAt queue.access) (takeFront 0))^[2]
      ([],[4,4,9])
    n.1 = [4,4] ∧ n.2 = [9] :=
  queue_run listEngine_logLaws 0 2 [4,4,9] []

theorem either_end_needs_order (e : End) :
    ¬StepLaw (bagPlan (α := Nat)) bagPlan bag Set.univ (peekAt e) := by
  intro valid
  have wrong := (occurrence_iff _).mp valid [1,2] [2,1] (List.Perm.swap 2 1 [])
  cases e <;> cases wrong

/-- An unordered peek might itself direct a subsequent deletion.
After that deletion the bags, too, differ. -/
def evict : Plan Nat where
  read := id
  read_perm _ := rfl
  add xs x := match xs with
    | [] => [.append x]
    | y::_ => [.erase y,.append x]
  remove _ x := [.erase x]

theorem reads_alone_insufficient :
    (∀ xs ys, bag xs = bag ys → bag (evict.read xs) = bag (evict.read ys)) ∧
    ¬StepLaw evict evict bag Set.univ bag := by
  refine ⟨fun _ _ => reads_bag _ _,?_⟩
  intro h
  have impossible := (h.edits [1,2] [2,1] (Set.mem_univ _)
    (Multiset.coe_eq_coe.mpr (List.Perm.swap 2 1 [])) (.add 3)).2
  exact (by decide : bag [2,3] ≠ bag [1,3]) impossible

/-- Avoiding a membership test can preserve every count while
reordering a set's already present row. -/
theorem set_reorders :
    edit setPlan [1,2] (.add 1) = [1,2] ∧
    edit obliviousSetPlan [1,2] (.add 1) = [2,1] ∧
    ¬StepLaw (setPlan (α := Nat)) obliviousSetPlan id Set.univ id := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  have wrong := (h.edits [1,2] [1,2] (Set.mem_univ _) rfl (.add 1)).2
  cases wrong

def key (n : Nat) := n / 10

theorem priority_tie :
    let byKey := fun a b => key a ≤ key b
    ¬StepLaw (priorityPlan byKey) (priorityPlan byKey) bag Set.univ id := by
  intro r
  have : Std.Total r := ⟨fun a b => le_total (key a) (key b)⟩
  have : IsTrans Nat r := ⟨fun _ _ _ => le_trans⟩
  intro h
  exact (by decide : 11 ≠ 12) ((priority_iff r).mp h 11 12 (by decide) (by decide))

theorem priority_total :
    StepLaw (priorityPlan (α := Nat) (· ≤ ·)) (priorityPlan (· ≤ ·)) bag Set.univ id :=
  (priority_iff _).mpr fun _ _ => le_antisymm

def keepFirst := mapPlan key (.refuse key)
def replaceHere := mapPlan key (.replace key)
def replaceLast := unorderedMapPlan key (.replace key)

theorem replacement_observations :
    StepLaw replaceHere replaceLast bag (uniqueKeys key) bag ∧
    edit replaceHere [10,20] (.add 11) = [11,20] ∧
    edit replaceLast [10,20] (.add 11) = [20,11] ∧
    ¬StepLaw replaceHere replaceLast id {xs | (xs.map key).Nodup} id := by
  refine ⟨map_switch_iff.mpr (fun _ _ _ => rfl),rfl,rfl,?_⟩
  intro h
  rcases (ordered_replace_iff _).mp h with inj|constant
  · exact (by decide : 10 ≠ 11) (inj rfl)
  · exact (by decide : key 10 ≠ key 20) (constant _ _)

theorem keep_and_replace_differ : ¬StepLaw keepFirst replaceLast bag (uniqueKeys key) bag := by
  intro h
  exact (by decide : 10 ≠ 11) (map_switch_iff.mp h 10 11 rfl)

/-- Without unique keys, choosing the first hit leaks order through
the write itself. Two previously equal bags acquire different rows. -/
theorem broken_key_invariant :
    bag [10,11] = bag [11,10] ∧
    edit replaceHere [10,11] (.add 12) = [12,11] ∧
    edit replaceLast [11,10] (.add 12) = [10,12] ∧
    ¬StepLaw replaceHere replaceLast bag Set.univ bag := by
  have same : bag [10,11] = bag [11,10] := Multiset.coe_eq_coe.mpr (List.Perm.swap 11 10 [])
  refine ⟨same,rfl,rfl,?_⟩
  intro h
  exact (by decide : bag [12,11] ≠ bag [10,12]) (h.edits _ _ (Set.mem_univ _) same (.add 12)).2

end Controls
end Mettapedia.Languages.MeTTa.SpacePlanBasis
