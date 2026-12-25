module

public import Mettapedia.Machines.AssignableArguments.ChangesTakenBack
public import Mettapedia.Machines.AssignableArguments.DecidedAtRetryControls

/-!
# Controls: which changes a retry takes back

The bar goes up as in SWI-Prolog (`swi`). An operation is named by its place in the program.

* `store_decides`: `X = a` is taken back when the alternative that knew `X` is still open at a store
  for good, and it is not when this alternative is cut before. The marks and notes say the same
  (`notes_decide`).
* `inner_retry_counts`: a change that an inner retry has taken back does not count for the outer one.
  Without this condition an assignment for good that came after the inner retry would be lost.
* `linked_stays`: an argument of a term that was linked for good is changed under two alternatives, and
  holds in the end what it held at the store. `save_comes_back`: another one gets back what it held at
  the save, which is older than the store.
* `holds_at_retry_hypotheses`: what a variable holds again depends on three things. Each is needed.
* `seen_after_collection`: a variable, a record and all notes went in a collection. What the alternative
  finds is still said by the program.

These use the three ways in which a variable can be known. The retried alternative knows it in
`seen_after_collection`, another one in `store_decides`, and in `linked_stays` it was there at a store
before the change.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments.Controls

deriving instance DecidableEq for Op

section Decide

variable {m : Late String} {ops : List (Op String)} {T s u v t : ℕ}

instance : Decidable (m.RaisesAt ops u) :=
  inferInstanceAs (Decidable (∃ op ∈ ops[u]?, (m.before ops u).raises op = true))

instance (op : Option (Op String)) (P : Op String → Prop) [DecidablePred P] :
    Decidable (∀ o, op = some o → P o) :=
  inferInstanceAs (Decidable (∀ o ∈ op, P o))

/-- On a program that is given, whether a change is taken back can be read off. -/
instance : Decidable (m.TakesBack ops T s v t) :=
  have : Decidable (∃ op, ops[t]? = some op ∧
      written (m.before ops t).toState op = some (v, true)) :=
    inferInstanceAs (Decidable (∃ op ∈ ops[t]?, _))
  decidable_of_iff ((s < t ∧ t < T) ∧
      (∃ op, ops[t]? = some op ∧ written (m.before ops t).toState op = some (v, true)) ∧
      (∀ r < T, t < r → ops[r]? = some .retry → ∀ s' ∈ (openSince ops r).head?, t < s') ∧
      (v < (m.before ops s).next ∨ v < (m.before ops t).bar ∨ ∃ u < T, t < u ∧ m.RaisesAt ops u ∧
        ∃ s' ∈ openSince ops u, s' < t ∧ v < (m.before ops s').next))
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

instance : Decidable (m.SetsBack ops T s v t) := decidable_of_iff _ Late.setsBack_iff.symm

end Decide

/-- The machine at the start. -/
def atStart : Late String := {rule := swi}

/-- The two programs of `collection_seen` and `store_between`. -/
def cutFirst : List (Op String) := boundOnce ++ thenLinked
def storeFirst : List (Op String) := storedInside "g" [some 3] ++ thenLinked

/-- **One store decides.** In the first program the alternative that knew `X` is cut before the store
of `T = f(X)`, and `X` keeps the `a`. In the second one `nb_linkval(j,g(b))` comes before the cut. So
the retry takes back the change that was made at the place 5, and `X` is free. -/
theorem store_decides :
    (¬ atStart.TakesBack cutFirst 8 0 0 5 ∧
      (atStart.before cutFirst 9).heap.store 0 = some (.located "a" [])) ∧
    (atStart.TakesBack storeFirst 11 0 0 5 ∧ (atStart.before storeFirst 12).heap.store 0 = none) := by
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel, ?_⟩
  · have back := (Late.retry_sets_back (m := atStart) (ops := cutFirst) (T := 8) (s := 0)
      (older := []) .empty rfl (by decide +kernel) (by decide +kernel)).1 0 8 (by decide +kernel)
    exact back.trans rfl
  · have back := (Late.retry_sets_back (m := atStart) (ops := storeFirst) (T := 11) (s := 0)
      (older := []) .empty rfl (by decide +kernel) (by decide +kernel)).1 0 5 (by decide +kernel)
    exact back.trans rfl

/-- The marks and the notes say the same (`late_keeps`): there is one record of `X`, and the retry
undoes it in the second program only. -/
theorem notes_decide :
    ((atStart.before cutFirst 8).step .retry).heap.store 0 = some (.located "a" []) ∧
    ((atStart.before storeFirst 11).step .retry).heap.store 0 = none :=
  ⟨(late_keeps (e := ⟨0, []⟩) (own := 0) rfl rfl 0).trans rfl,
    (late_keeps (e := ⟨0, []⟩) (own := 0) rfl rfl 0).trans rfl⟩

/-- `T = f(X), ( ( setarg(1,T,a), fail ; nb_setarg(1,T,b) ), fail ; … )`. -/
def assignedAfterInner : List (Op String) :=
  [.build true "f" [none], .save, .save, const "a", .assign true 1 0 (some 2), .retry, const "b",
    .assign false 1 0 (some 2), .retry]

/-- **What an inner retry has taken back does not count for the outer one.** The outer alternative
knew the argument, and the change at the place 4 was made since its save. But it does not stand any
more. So the argument keeps the `b`, and does not get back what it held before this change. -/
theorem inner_retry_counts :
    (written (atStart.before assignedAfterInner 4).toState (.assign true 1 0 (some 2)) =
        some (0, true) ∧ 0 < (atStart.before assignedAfterInner 1).next ∧
      (atStart.before assignedAfterInner 4).heap.store 0 = none) ∧
    ¬ atStart.TakesBack assignedAfterInner 8 1 0 4 ∧
    (atStart.before assignedAfterInner 9).heap.store 0 = some (.located "b" []) := by
  refine ⟨⟨rfl, by decide +kernel, rfl⟩, by decide +kernel, ?_⟩
  have back := (Late.retry_sets_back (m := atStart) (ops := assignedAfterInner) (T := 8) (s := 1)
    (older := []) .empty rfl (by decide +kernel) (by decide +kernel)).1 0 8 (by decide +kernel)
  exact back.trans rfl

/-- `T = f(X), X = a, nb_linkval(k,T), ( setarg(1,T,b), fail ; … )`, then `last`, then `fail`. -/
def linkedThen (last : Op String) : List (Op String) :=
  [.save, .build true "f" [none], const "a", .bind 0 2, .put 0 1, .save, const "b",
    .assign true 1 0 (some 3), .retry, const "c", last, .retry]

/-- **A linked term keeps what its argument held at the store**, which is the operation at the place
4. The argument was changed twice since, under two alternatives. No change made before the store is
taken back, because no alternative knew the argument then. -/
theorem linked_stays :
    let ops := linkedThen (.assign true 1 0 (some 3))
    (atStart.before ops 11).heap.store 0 = some (.located "c" []) ∧
    (atStart.before ops 12).heap.store 0 = some (.located "a" []) := by
  refine ⟨rfl, (Late.holds_at_retry (m := atStart) (T := 11) (s := 0) (older := []) (u := 5) .empty
    rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans rfl⟩ <;> decide +kernel

/-- `T = f(a), ( ( setarg(1,T,b), nb_linkval(k,T) -> setarg(1,T,c), fail ; true ) ; … )`. -/
def assignedAround : List (Op String) :=
  [const "a", .build true "f" [some 0], .save, .save, const "b", .assign true 1 0 (some 2),
    .put 0 1, .cut 1, const "c", .assign true 1 0 (some 3), .retry]

/-- **What was there at the save comes back**, the `a`, although `T` held the `b` when it was linked.
The alternative knew the argument, so its retry takes back the change before the store too. -/
theorem save_comes_back :
    (atStart.before assignedAround 7).heap.store 0 = some (.located "b" []) ∧
    (atStart.before assignedAround 10).heap.store 0 = some (.located "c" []) ∧
    (atStart.before assignedAround 11).heap.store 0 = some (.located "a" []) := by
  refine ⟨rfl, rfl, (Late.undone_writes (m := atStart) (T := 10) (s := 2) (older := []) .empty rfl
    ?_ ?_ ?_ ?_).trans rfl⟩ <;> decide +kernel

/-- What `Late.holds_at_retry` asks of a variable: it is known, nothing assigns it for good, and no
retry takes back an older change. -/
def asked (ops : List (Op String)) (T s u v : ℕ) : Bool × Bool × Bool :=
  (decide (v < (atStart.before ops s).next ∨ v < (atStart.before ops u).bar),
    decide (∀ t < T, u ≤ t → ∀ op, ops[t]? = some op →
      written (atStart.before ops t).toState op ≠ some (v, false)),
    decide (∀ r ≤ T, u ≤ r → ops[r]? = some .retry → ∀ s' ∈ (openSince ops r).head?,
      ∀ t < u, ¬ atStart.TakesBack ops r s' v t))

/-- `( T = f(X), X = a, fail ; … )`. -/
def newBound : List (Op String) := [.save, .build true "f" [none], const "a", .bind 0 2, .retry]

/-- `T = f(X), ( ( X = a, nb_linkval(k,T), fail ; fail ) ; … )`. -/
def linkedInside : List (Op String) :=
  [.build true "f" [none], .save, .save, const "a", .bind 0 2, .put 0 1, .retry, .retry]

/-- **`Late.holds_at_retry` needs all that it asks for.** Each time one thing is missing, and the
argument, the variable 0, holds something else after the retry than at the time `u`.
* It is new since the save and lies above the bar. Nobody can get at it after the retry.
* It was assigned for good since the store, by `nb_setarg(1,T,c)`.
* A retry takes back `X = a`, which came before the store. It is not the last one: when this comes,
  the change does not stand any more. The kept term is `f(_)`. -/
theorem holds_at_retry_hypotheses :
    let assigned := linkedThen (.assign false 1 0 (some 3))
    (asked newBound 4 0 2 0 = (false, true, true) ∧
      (atStart.before newBound 2).heap.store 0 = none ∧
      (atStart.before newBound 5).heap.store 0 = some (.located "a" [])) ∧
    (asked assigned 11 0 5 0 = (true, false, true) ∧
      (atStart.before assigned 5).heap.store 0 = some (.located "a" []) ∧
      (atStart.before assigned 12).heap.store 0 = some (.located "c" [])) ∧
    asked linkedInside 7 1 6 0 = (true, true, false) ∧
      (atStart.TakesBack linkedInside 6 2 0 4 ∧ ¬ atStart.TakesBack linkedInside 7 1 0 4) ∧
      (atStart.before linkedInside 6).heap.store 0 = some (.located "a" []) ∧
      (atStart.before linkedInside 8).heap.store 0 = none := by
  refine ⟨⟨?_, rfl, rfl⟩, ⟨?_, rfl, rfl⟩, ?_, ?_, rfl, rfl⟩ <;> decide +kernel

/-- **After a collection the program still says what the alternative finds.** The variable 1 is gone,
and so are a record and all notes (`collected_on_the_way`). `X` is the variable 0. The retry sets it
back to the place 12, where it was free. `Y`, the variable 2, stays as it is, `a`. The two stand in the
collected machine in their order, wherever they are, and the kept term mentions `Y` there. -/
theorem seen_after_collection :
    let ops := untilCollection ++ fromCollection
    let n := afterCollection.step .retry
    (atStart.SetsBack ops 13 1 0 12 ∧ atStart.SetsBack ops 13 1 2 13) ∧
    ∃ place : ℕ → ℕ, place 0 < place 2 ∧ n.kept 1 = some (.shared "f" [.var (place 2)]) ∧
      n.heap.store (place 0) = none ∧ n.heap.store (place 2) = some (.located "a" []) := by
  intro ops n
  have back : atStart.SetsBack ops 13 1 0 12 := by decide +kernel
  have stay : atStart.SetsBack ops 13 1 2 13 := by decide +kernel
  obtain ⟨gone, regs, place, spares, forgot, move, kept, finds⟩ :=
    Late.Run.after_retry (m := atStart) (ops := ops) (T := 13) (s := 1) (older := [])
      (collected_run [.retry] (fromCollection.drop 1)) .empty rfl (Late.allocated_empty swi)
      (late_follows_of_downward rfl) (by decide +kernel) (by decide +kernel)
  have atX := (forgot.2 0).resolve_right fun no => spares.1 0 (.head _) no.1
  have readX : Reads (View.state {(atStart.before ops 14).toState.view with regs := regs}) (.var 0) :=
    .inl ⟨_, List.mem_of_getElem? (atX.trans rfl), .here⟩
  have readY : Reads (View.state {(atStart.before ops 14).toState.view with regs := regs}) (.var 2) :=
    .inr ⟨1, .shared "f" [.var 2], rfl, .part (.head _) .here⟩
  exact ⟨⟨back, stay⟩, place, move.order 0 2 readX readY Nat.zero_lt_two, (kept 1).trans rfl,
    (finds 0 12 readX back).trans rfl, (finds 2 13 readY stay).trans rfl⟩

end Mettapedia.Machines.AssignableArguments.Controls
