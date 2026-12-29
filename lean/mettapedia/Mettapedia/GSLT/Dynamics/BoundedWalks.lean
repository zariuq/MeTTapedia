module

public import Mettapedia.GSLT.Dynamics.ChainAggregation

/-!
# Bounded walks as messages, including the empty walk

A route and its weight are different observations. Keep rows in
traversal order, add over occurrences, and extend weights on the
right. No convergence or closure operation on cycles is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.BoundedWalks

open ChainAggregation JoinAggregation

variable {V W : Type*} [DecidableEq V]

/-- The exact law for passing a group through one edge. The empty
group tests annihilation and two parallel rows test distributivity.
No assumption on multiplication in the other argument is needed. -/
theorem factor_iff [AddCommMonoid W] [Mul W] (v : V) (w : W) :
    (∀ rows : List (Path V W),
      groupSum Path.endpoint (fun p => p.weight * w) rows v =
        groupSum Path.endpoint Path.weight rows v * w) ↔
      0 * w = 0 ∧ ∀ x y : W, (x+y)*w = x*w + y*w := by
  constructor
  · intro rows
    refine ⟨(rows []).symm, fun x y => ?_⟩
    simpa [groupSum] using (rows [⟨[],v,x⟩, ⟨[],v,y⟩]).symm
  rintro ⟨zero,add⟩ rows
  induction rows with
  | nil => simp [zero]
  | cons p ps ih =>
    rw [groupSum_cons, groupSum_cons, ih, add]
    split <;> simp [zero]

variable [Semiring W]

def origin (v : V) : Path V W := ⟨[],v,1⟩

def startAt (v : V) : V → W := fun x => if v = x then 1 else 0

theorem ordered (v : V) (layers : List (List (Edge V W))) :
    summary (enumerateFrom [origin v] layers) = runFrom (startAt v) layers := by
  rw [summary_enumerateFrom]
  have first : summary [origin v] = (startAt v : V → W) := by
    funext x
    simp [summary,groupSum_cons,origin,startAt]
  rw [first]

/-- Reference: enumerate each allowed length independently, retaining
all actual paths, including repetitions of a vertex or edge. -/
def walks (v : V) (edges : List (Edge V W)) (bound : ℕ) :=
  (List.range (bound+1)).flatMap fun k =>
    enumerateFrom [origin v] (List.replicate k edges)

/-- One pass of the recurrence keeps the newest layer and the
cumulative table. Extending the cumulative table instead would count
short walks again. -/
def advance (edges : List (Edge V W)) (st : (V → W) × (V → W)) :=
  let next := step st.1 edges
  (next, st.2 + next)

def tables (v : V) (edges : List (Edge V W)) (bound : ℕ) :=
  (advance edges)^[bound] (startAt v, startAt v)

theorem one_more (xs : List (List (Edge V W))) (last : List (Edge V W)) (f : V → W) :
    runFrom f (xs ++ [last]) = step (runFrom f xs) last := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- Agreement at every destination, not just at a queried vertex. -/
theorem bounded (v : V) (edges : List (Edge V W)) (n : ℕ) :
    (tables v edges n).1 = runFrom (startAt v) (List.replicate n edges) ∧
    (tables v edges n).2 = summary (walks v edges n) := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    simpa [walks, tables, List.range_one, runFrom] using (ordered v ([] : List (List (Edge V W)))).symm
  | succ n ih =>
    rw [show tables v edges (n+1) = advance edges (tables v edges n) by
          simp [tables,Function.iterate_succ_apply']]
    have last : List.replicate (n+1) edges = List.replicate n edges ++ [edges] := by
      exact List.replicate_add n 1 edges
    have snoc : walks v edges (n+1) = walks v edges n ++
        enumerateFrom [origin v] (List.replicate (n+1) edges) := by
      unfold walks
      rw [List.range_succ, List.flatMap_append]
      simp
    rw [snoc,last,one_more]
    refine ⟨by simp [advance,ih.1], ?_⟩
    funext y
    rw [summary,groupSum_append]
    change _ = summary _ y + summary _ y
    rw [ordered, one_more]
    simp [advance,ih.1,ih.2]

/-- Reusing the same row twice is invisible to every continuation of
the aggregate exactly for idempotent addition. Testing a single loop
of arbitrary weight already forces the law. -/
theorem duplicate_iff (v : V) :
    (∀ (before after : List (List (Edge V W))) e es,
      runFrom (startAt v) (before ++ (e :: e :: es) :: after) =
      runFrom (startAt v) (before ++ (e :: es) :: after)) ↔
    ∀ x : W, x + x = x := by
  constructor
  · intro same x
    have test := congrFun (same [] [] ⟨v,v,x⟩ []) v
    simpa [runFrom, step, groupTable_apply, groupSum_cons, startAt] using test
  intro idem before after e es
  generalize (startAt v : V → W) = f
  induction before generalizing f with
  | cons front rest ih => exact ih _
  | nil =>
    simp only [List.nil_append, runFrom]
    congr 1
    funext y
    simp only [step,groupTable_apply,groupSum_cons,← add_assoc,idem]

theorem parallel_count (v : V) :
    let e : Edge V ℕ := ⟨v,v,1⟩
    (tables v [e,e] 2).2 v = 7 ∧ (tables v [e] 2).2 v = 3 := by
  simp [tables, Function.iterate_succ_apply', advance, step, groupTable_apply,
    groupSum_cons, startAt]

/-- Parallel loops double the newest layer at every step. A batch that
asked for the paths themselves would need all of these occurrences. -/
theorem parallel_growth (v : V) (n : ℕ) :
    let e : Edge V ℕ := ⟨v,v,1⟩
    let result := tables v [e,e] n
    result.1 v = 2^n ∧ result.2 v + 1 = 2^(n+1) := by
  induction n with
  | zero => simp [tables, startAt]
  | succ n ih =>
    let e : Edge V ℕ := ⟨v,v,1⟩
    let old := tables v [e,e] n
    have d : step old.1 [e,e] v = old.1 v + old.1 v := by
      simp [step, groupTable_apply, groupSum_cons, e]
    obtain ⟨current, past⟩ := ih
    change old.1 v = 2^n at current
    change old.2 v + 1 = 2^(n+1) at past
    have transition := show tables v [e,e] (n+1) = advance [e,e] old by
      simp [old,tables,Function.iterate_succ_apply']
    change (tables v [e,e] (n+1)).1 v = _ ∧ (tables v [e,e] (n+1)).2 v + 1 = _
    rw [transition]
    simp only [advance, Pi.add_apply, d, current, pow_succ]
    rw [pow_succ] at past
    omega

end Mettapedia.GSLT.Dynamics.BoundedWalks
