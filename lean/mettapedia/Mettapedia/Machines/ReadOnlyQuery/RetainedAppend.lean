module

public import Mettapedia.Machines.ReadOnlyQueryAppend

/-!
# Resuming an adaptive query after new rows arrive

A page can be cut before the query has selected its next key. Only
the reads already made constrain resumption. Exactness here concerns
the entire prefix certificate and its residual, not equality of final
answers alone. A later page may ask new questions of the new store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery

universe u v w
variable {Key : Type u} {Value : Type v} {Answer : Type w}

/-- Retaining the performed reads is necessary and sufficient for
reconstructing this very cut, including its continuation. -/
theorem pause_eq_iff (old new : Key → Value) (n : ℕ) (p : Program Key Value Answer) :
    pausePrefix new n p = pausePrefix old n p ↔ Agrees new (pausePrefix old n p).1 := by
  constructor
  · intro same
    rw [← same]
    exact pausePrefix_agrees new n p
  · induction n generalizing p with
    | zero => intro; rfl
    | succ n ih =>
      cases p with
      | pure => intro; rfl
      | read k next =>
        intro ok
        have head : new k = old k := ok (k,old k) (by simp [pausePrefix])
        have tail : Agrees new (pausePrefix old n (next (old k))).1 :=
          fun r hr => ok r (List.mem_cons_of_mem _ hr)
        simp only [pausePrefix, head, ih _ tail]

namespace Append

variable {Row : Type v} (selects : Key → Row → Bool)

/-- A program reads its own rows, then those of the modules it links. What it
adds lands between the two, and a read notices just the added rows it selects. -/
theorem bucket_eq_iff (rows delta linked : List Row) (k : Key) :
    bucket selects (rows ++ delta ++ linked) k = bucket selects (rows ++ linked) k ↔
      ∀ r ∈ delta, selects k r = false := by
  simp [bucket, List.filter_append, List.filter_eq_nil_iff]

variable (rows delta linked : List Row) (p : Program Key (List Row) Answer)

/-- The check uses only the requested keys and added rows. In particular
it needs no equality procedure on stores or residual programs. -/
def accepts (state : Retained.State Key (List Row) Answer) : Bool :=
  misses selects (state.1.map Prod.fst) delta

theorem accepts_iff {s : Retained.State Key (List Row) Answer}
    (valid : Agrees (bucket selects (rows ++ linked)) s.1) :
    accepts selects delta s = true ↔
      Agrees (bucket selects (rows ++ delta ++ linked)) s.1 := by
  rw [accepts, misses_iff]
  constructor
  · intro ok read mem
    exact ((bucket_eq_iff selects rows delta linked read.1).mpr
      (ok _ (List.mem_map_of_mem mem))).trans (valid read mem)
  · intro agrees k hk
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hk
    exact (bucket_eq_iff selects rows delta linked _).mp
      ((agrees entry present).trans (valid entry present).symm)

theorem cut_iff (fuel : ℕ) :
    accepts selects delta (pausePrefix (bucket selects (rows ++ linked)) fuel p) = true ↔
      pausePrefix (bucket selects (rows ++ delta ++ linked)) fuel p =
        pausePrefix (bucket selects (rows ++ linked)) fuel p := by
  rw [pause_eq_iff]
  exact accepts_iff selects rows delta linked (pausePrefix_agrees _ _ _)

/-- The fresh comparison includes the later reads and the exact
continuation. Future rows need not have been present when we paused. -/
theorem resume (first extra : ℕ)
    (ok : accepts selects delta
      (pausePrefix (bucket selects (rows ++ linked)) first p) = true) :
    Retained.resume (bucket selects (rows ++ delta ++ linked)) extra
      (pausePrefix (bucket selects (rows ++ linked)) first p) =
      pausePrefix (bucket selects (rows ++ delta ++ linked)) (first + extra) p := by
  rw [← (cut_iff selects rows delta linked p first).mp ok, pausePrefix_add]
  rfl

/-- A changed read cannot be repaired by waiting for a later page,
nor by adding still more rows. Even retaining just the old read *prefix*
is then impossible. The answer alone could nevertheless be unchanged. -/
theorem incompatible (first : ℕ)
    (changed : accepts selects delta
      (pausePrefix (bucket selects (rows ++ linked)) first p) = false)
    (later : List Row) (budget : ℕ) :
    ¬ ((pausePrefix (bucket selects (rows ++ linked)) first p).1 <+:
        (pausePrefix (bucket selects (rows ++ (delta ++ later) ++ linked)) budget p).1) := by
  intro included
  have keep : Agrees (bucket selects (rows ++ (delta ++ later) ++ linked))
      (pausePrefix (bucket selects (rows ++ linked)) first p).1 :=
    fun r hr => pausePrefix_agrees _ budget p r (included.mem hr)
  have impossible := (accepts_iff selects rows (delta ++ later) linked
    (pausePrefix_agrees _ first p)).mpr keep
  unfold accepts at impossible changed
  rw [misses_append, changed] at impossible
  contradiction

/-- Arbitrarily many interleaved edits and pages beside the same linked rows.
Refusal has no successor. A zero budget still revalidates the entire prior
history. -/
inductive Journey (select : Key → Row → Bool) (linked : List Row)
    (q : Program Key (List Row) Answer) :
    List Row → ℕ → Retained.State Key (List Row) Answer → Prop where
  | start (initial : List Row) : Journey select linked q initial 0 (Retained.begin q)
  | advance {before n state} : Journey select linked q before n state →
      (suffix : List Row) → (more : ℕ) → accepts select suffix state = true →
      Journey select linked q (before ++ suffix) (n + more)
        (Retained.resume (bucket select (before ++ suffix ++ linked)) more state)

theorem Journey.fresh {n s} (path : Journey selects linked p rows n s) :
    s = pausePrefix (bucket selects (rows ++ linked)) n p := by
  induction path with
  | start => rfl
  | advance _ delta more ok ih =>
    subst ih
    exact resume _ _ _ _ _ _ _ ok

/-- The linked rows must stay as they were. Here they gain a row that was read,
together with a harmless row of the program's own. -/
example : accepts (fun key row : ℕ => key == row) [2]
      (pausePrefix (bucket (fun key row : ℕ => key == row) ([1] ++ [1])) 1
        (.read 1 fun found => .pure found.length)) = true ∧
    pausePrefix (bucket (fun key row : ℕ => key == row) ([1] ++ [2] ++ [1, 1])) 1
        (.read 1 fun found => .pure found.length) ≠
      pausePrefix (bucket (fun key row : ℕ => key == row) ([1] ++ [1])) 1
        (.read 1 fun found => .pure found.length) := by
  refine ⟨by decide, fun same => ?_⟩
  have := congrArg (fun state => state.1.map (fun entry => entry.2.length)) same
  simp [pausePrefix, bucket] at this

end Append

end Mettapedia.Machines.ReadOnlyQuery
