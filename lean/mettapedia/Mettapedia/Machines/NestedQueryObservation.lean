module

public import Mettapedia.Machines.NestedQueryEffects

/-!
# When a live nested read can use a single snapshot

Give each completed match to an arbitrary deterministic update. A level
of the live query sees the store at its own entry. The snapshot query
chooses all its matches in the initial store. In either case the answer
of the body may depend on the complete match and the store it receives.

For fixed updates, the ordered match trace is an exact test of agreement
for every such observer. It need not record failed prefixes. This tests
a whole run, whereas the invariant in `NestedQueryEffects` gives a
sufficient condition without running the live query.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.NestedQuerySchedule

open Mettapedia.Machines.NestedQueryEffects

universe u v w
variable {Row : Type u} {Answer : Type v}

/-- Replay one branch at a time, retaining both the state threaded between
branches and the answers emitted within each one. -/
private theorem sequence_replay {Item : Type w} (body : Body Row Answer)
    (log : Item → List Row → List Row × List (List Row))
    (act : Item → List Row → List Row × List Answer)
    (branch : ∀ x s, (act x s).1 = (log x s).1 ∧
        act x s = sequence body (log x s).2 (s, [])) (xs : List Item) (s : List Row) :
    (sequence act xs (s, [])).1 = (sequence log xs (s, [])).1 ∧
    sequence act xs (s, []) = sequence body (sequence log xs (s, [])).2 (s, []) := by
  induction xs generalizing s with
  | nil => simp [sequence]
  | cons x xs ih =>
    simp only [sequence, List.nil_append]
    rw [sequence_answers act xs, sequence_answers log xs]
    simp only [sequence_append]
    rw [← (branch x s).2]
    conv_rhs => rhs; arg 3; rw [← Prod.eta (act x s)]
    rw [sequence_answers body _ (act x s).1 (act x s).2, (branch x s).1]
    constructor
    · exact (ih _).1
    · rw [(ih _).2]

/-- Every completed choice is observable, even when a particular answer
projection would drop it. -/
def visits (write : List Row → List Row → List Row) : Body Row (List Row) :=
  fun chosen s => (write chosen s, [chosen])

/-- The order of completed choices determines the final state and all
answers. This includes duplicate choices and empty output segments. -/
theorem source_replay (body : Body Row Answer) (levels : List (Level Row))
    (chosen s : List Row) :
    let log := source id (visits fun t st => (body t st).1) levels chosen s
    (source id body levels chosen s).1 = log.1 ∧
    source id body levels chosen s = sequence body log.2 (s, []) := by
  induction levels generalizing chosen s with
  | nil => simp [source, visits, sequence]
  | cons level rest ih =>
    simp only [source, id_eq]
    exact sequence_replay body _ _ (fun row st => ih (chosen ++ [row]) st) _ _

private theorem sequence_visits (write : List Row → List Row → List Row)
    (choices : List (List Row)) (s : List Row) :
    (sequence (visits write) choices (s, [])).2 = choices := by
  induction choices generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [sequence, visits, List.nil_append]
    rw [sequence_answers]
    exact congrArg (List.cons t) (ih _)

/-- Holding effects fixed, the live and frozen schedules agree on all
observations exactly when the live run visits the snapshot join in order.
The observer may inspect the state before each update and emit any list. -/
theorem read_scope_iff (write : List Row → List Row → List Row)
    (levels : List (Level Row)) (s : List Row) :
    (∀ (A : Type u) (emit : List Row → List Row → List A),
      let body : Body Row A := fun t st => (write t st, emit t st)
      source id body levels [] s = fused body levels s) ↔
    (source id (visits write) levels [] s).2 = join s levels [] := by
  constructor
  · intro h
    have e : source id (visits write) levels [] s = fused (visits write) levels s :=
      h (List Row) (fun t _ => [t])
    rw [e, fused, sequence_visits]
  · intro same A emit
    exact (source_replay (fun t st => (write t st, emit t st)) levels [] s).2.trans
      (congrArg (fun ts => sequence (fun t st => (write t st, emit t st)) ts (s, [])) same)

/-- A projection depending only on the chosen tuple cannot see the
intermediate stores, even when producing several answers per tuple. -/
private theorem sequence_projection (write : List Row → List Row → List Row)
    (emit : List Row → List Answer) (choices : List (List Row)) (s : List Row) :
    (sequence (fun t st => (write t st, emit t)) choices (s, [])).2 = choices.flatMap emit := by
  induction choices generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [sequence, List.nil_append, List.flatMap_cons]
    rw [sequence_answers]
    exact congrArg (emit t ++ ·) (ih _)

/-- The corresponding criterion for bags of projected tuples. A client
that also observes effects must check the final store independently. -/
theorem read_scope_bag_iff (write : List Row → List Row → List Row)
    (levels : List (Level Row)) (s : List Row) :
    (∀ (A : Type u) (emit : List Row → List A),
      let body : Body Row A := fun t st => (write t st, emit t)
      (source id body levels [] s).2.Perm (fused body levels s).2) ↔
    (source id (visits write) levels [] s).2.Perm (join s levels []) := by
  constructor
  · intro h
    have e : (source id (visits write) levels [] s).2.Perm (fused (visits write) levels s).2 :=
      h (List Row) (fun t => [t])
    rwa [fused, sequence_visits] at e
  · intro same A emit
    dsimp only
    rw [(source_replay _ levels [] s).2, fused, sequence_projection, sequence_projection]
    exact List.Perm.flatMap_right emit same

namespace ReadScope

/-- Left rows 0 and 1 match right rows 2 and 3, respectively. -/
def pairs : List (Level ℕ) :=
  [fun _ x => decide (x < 2), fun taken y => decide (2 ≤ y) && taken == [y - 2]]

/-- The later right row never coexists with its left row. -/
theorem mixed :
    let change := fun (_ : List ℕ) (rows : List ℕ) => (rows.erase 1) ++ [3]
    let body := visits change
    let s := [0, 1, 2]
    (source id body pairs [] s).2 = [[0, 2], [1, 3]] ∧
    (fused body pairs s).2 = [[0, 2]] ∧
    (source id body pairs [] (change [] s)).2 = [[0, 2]] := by
  decide

/-- A real write can be invisible to every later lookup. Both copies of
the first occurrence's payload are still observed. -/
theorem unrelated :
    let change := fun (_ : List ℕ) (rows : List ℕ) => 4 :: rows
    let s := [0, 0, 2]
    (source id (visits change) pairs [] s).2 = join s pairs [] ∧
    join s pairs [] = [[0, 2], [0, 2]] := by
  decide

/-- Permuting a later read can preserve multiplicity without preserving
the order in which the observer receives answers. -/
theorem order_visible :
    let change := fun (_ : List ℕ) (_ : List ℕ) => [0, 1, 3, 2]
    let levels : List (Level ℕ) := [fun _ x => decide (x < 2), fun _ y => decide (2 ≤ y)]
    let live := (source id (visits change) levels [] [0, 1, 2, 3]).2
    let frozen := join [0, 1, 2, 3] levels []
    live.Perm frozen ∧ live ≠ frozen := by
  decide

end ReadScope

#print axioms source_replay
#print axioms read_scope_iff
#print axioms read_scope_bag_iff
#print axioms ReadScope.mixed
#print axioms ReadScope.unrelated
#print axioms ReadScope.order_visible

end Mettapedia.Machines.NestedQuerySchedule
